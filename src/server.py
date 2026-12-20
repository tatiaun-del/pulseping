#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
CCTV Tester para Android (Termux)
Herramienta de red para técnicos de CCTV: estado del enlace Ethernet, escáner
de red continuo (estilo PingInfoView), descubrimiento de cámaras (ONVIF y
Hikvision SADP), ping continuo con prueba de calidad de enlace, escáner de
puertos y obtención de URLs RTSP por ONVIF.

Solo usa la biblioteca estándar de Python. Uso:
    python cctvtester.py            (abre http://127.0.0.1:8080 en Chrome)
"""
import argparse
import base64
import datetime
import fcntl
import hashlib
import ipaddress
import json
import os
import random
import re
import select
import shutil
import socket
import struct
import subprocess
import sys
import threading
import time
import urllib.request
import uuid
from concurrent.futures import ThreadPoolExecutor
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from urllib.parse import parse_qs, unquote, urlparse

VERSION = "2.7"
# enlace de descarga de la última versión (lo rellena build.py desde update_url.txt)
UPDATE_URL = "__UPDATE_URL__"
HTML = r"""__UI_HTML__"""

# ---------------------------------------------------------------- utilidades


def run(cmd, timeout=4):
    try:
        r = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout)
        return r.stdout
    except Exception:
        return ""


def rd(path):
    try:
        with open(path) as f:
            return f.read().strip()
    except Exception:
        return None


def rd_int(path):
    v = rd(path)
    try:
        return int(v)
    except (TypeError, ValueError):
        return None


# Prefijos MAC (OUI) de fabricantes habituales en CCTV y redes (aproximado).
OUI = {}
_OUI_SRC = {
    "Hikvision": "28:57:BE 44:19:B6 4C:BD:8F 54:C4:15 58:03:FB BC:AD:28 C0:56:E3 C4:2F:90 "
                 "A4:14:37 18:68:CB 8C:E7:48 24:28:FD 98:DF:82 64:DB:8B 68:6D:BC 80:BE:AF "
                 "94:E1:AC BC:5E:33 E0:BA:AD 08:54:11 10:12:FB 24:0F:9B 2C:A5:9C 34:09:62 "
                 "40:AC:BF 54:8C:81 5C:34:5B 74:3F:C2 80:7C:62 88:DE:39 A4:A4:59 AC:B9:2F "
                 "AC:CB:51 B4:A3:82 C8:A7:02 D4:E8:53 E0:CA:3C E4:D5:8B F8:4D:FC",
    "Dahua": "3C:EF:8C 90:02:A9 4C:11:BF 14:A7:8B E0:50:8B 38:AF:29 08:ED:ED 9C:14:63 "
             "A0:BD:1D B4:4C:3B BC:32:5F C0:39:5A D4:43:0E E4:24:6C F4:B1:C2 FC:5F:49 "
             "24:52:6A 30:DD:AA 6C:1C:71 74:C9:29 88:26:3F",
    "Uniview": "48:EA:63 6C:F1:7E 88:26:3F",
    "Axis": "00:40:8C AC:CC:8E B8:A4:4F E8:27:25",
    "Hanwha (Samsung)": "00:09:18 00:16:6C 44:B4:23",
    "Bosch": "00:07:5F 00:04:63",
    "Vivotek": "00:02:D1",
    "Reolink": "EC:71:DB",
    "Ezviz": "0C:75:6C 34:C6:DD 40:F4:FD 64:F2:FB 9C:8E:CD E0:CA:94",
    "Imou": "3C:E3:6B",
    "Ubiquiti": "00:27:22 04:18:D6 18:E8:29 24:5A:4C 44:D9:E7 68:72:51 74:83:C2 78:8A:20 "
                "80:2A:A8 B4:FB:E4 D0:21:F9 E0:63:DA F0:9F:C2 FC:EC:DA",
    "TP-Link": "14:CC:20 50:C7:BF 60:A4:B7 98:DA:C4 A0:F3:C1 B0:4E:26 C0:25:E9 E8:48:B8 F4:F2:6D",
    "Mikrotik": "00:0C:42 2C:C8:1B 48:8F:5A 4C:5E:0C 64:D1:54 6C:3B:6B B8:69:F4 CC:2D:E0 D4:CA:6D E4:8D:8C",
    "Cisco": "00:1B:54 00:26:0B 58:97:1E 70:10:6F",
    "Synology": "00:11:32",
    "Raspberry Pi": "B8:27:EB DC:A6:32 E4:5F:01 D8:3A:DD",
    "Xiongmai (XMeye)": "00:12:12 00:12:13 00:12:14 00:12:15 00:12:16 00:12:17",
}
for _v, _l in _OUI_SRC.items():
    for _p in _l.split():
        OUI[_p.upper()] = _v


def vendor_of(mac):
    if not mac:
        return ""
    return OUI.get(mac.upper()[:8], "")


def norm_mac(m):
    if not m:
        return ""
    h = re.sub(r"[^0-9a-fA-F]", "", m)
    if len(h) != 12:
        return m
    return ":".join(h[i:i + 2] for i in range(0, 12, 2)).upper()


# ---------------------------------------------------------------- interfaces

SIOCGIFFLAGS, SIOCGIFADDR, SIOCGIFNETMASK, SIOCGIFHWADDR = 0x8913, 0x8915, 0x891B, 0x8927
SKIP_PREFIX = ("lo", "dummy", "ifb", "sit", "ip6tnl", "ip_vti", "ip6_vti", "ip6gre", "gre", "tunl",
               "erspan", "p2p", "bond", "teql", "umts_dummy", "veth", "docker", "virbr")


def _ioctl(name, req):
    s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
    try:
        return fcntl.ioctl(s.fileno(), req, struct.pack("256s", name[:15].encode()))
    finally:
        s.close()


def iface_kind(name):
    n = name.lower()
    if n.startswith(("eth", "enx", "en", "usbeth", "lan")):
        return "ethernet"
    if n.startswith(("wlan", "wifi", "wl", "swlan", "ap")):
        return "wifi"
    if n.startswith(("rmnet", "ccmni", "seth", "v4-", "clat", "pdp", "rev_rmnet", "radio")):
        return "movil"
    if n.startswith(("rndis", "usb", "ncm")):
        return "usb-tether"
    if n.startswith(("tun", "wg", "ppp")):
        return "vpn"
    return "otra"


def _ip_cmd_addrs():
    """Respaldo: direcciones IPv4 desde 'ip -o -4 addr'."""
    res = {}
    for line in run(["ip", "-o", "-4", "addr"]).splitlines():
        m = re.search(r"^\d+:\s+(\S+?)(?:@\S+)?\s+inet\s+([\d.]+)/(\d+)", line)
        if m:
            res.setdefault(m.group(1), (m.group(2), int(m.group(3))))
    return res


def list_ifnames():
    names = set()
    try:
        names.update(n for _, n in socket.if_nameindex())
    except Exception:
        pass
    try:
        names.update(os.listdir("/sys/class/net"))
    except Exception:
        pass
    names.update(_ip_cmd_addrs().keys())
    return sorted(n for n in names if not n.startswith(SKIP_PREFIX))


def gateways():
    gw = {}
    out = run(["ip", "route", "show", "table", "all"]) or run(["ip", "route"])
    for line in out.splitlines():
        m = re.match(r"default via ([\d.]+) dev (\S+)", line)
        if m:
            gw.setdefault(m.group(2), m.group(1))
    return gw


def iface_info(name, ipfallback=None, gws=None):
    info = {"name": name, "kind": iface_kind(name), "ip": None, "prefix": None, "mask": None,
            "mac": None, "up": None, "carrier": None, "speed": None, "duplex": None,
            "carrier_changes": None, "rx_crc_errors": None, "rx_errors": None, "tx_errors": None,
            "rx_dropped": None, "rx_bytes": None, "tx_bytes": None, "gateway": None, "index": None}
    try:
        info["index"] = socket.if_nametoindex(name)
    except Exception:
        pass
    try:
        flags = struct.unpack("H", _ioctl(name, SIOCGIFFLAGS)[16:18])[0]
        info["up"] = bool(flags & 0x1)
        info["carrier"] = bool(flags & 0x40)  # IFF_RUNNING
    except Exception:
        pass
    try:
        info["ip"] = socket.inet_ntoa(_ioctl(name, SIOCGIFADDR)[20:24])
        mask = socket.inet_ntoa(_ioctl(name, SIOCGIFNETMASK)[20:24])
        info["mask"] = mask
        info["prefix"] = ipaddress.IPv4Network("0.0.0.0/" + mask).prefixlen
    except Exception:
        if ipfallback and name in ipfallback:
            info["ip"], info["prefix"] = ipfallback[name]
            info["mask"] = str(ipaddress.IPv4Network("0.0.0.0/%d" % info["prefix"]).netmask)
    try:
        hw = _ioctl(name, SIOCGIFHWADDR)[18:24]
        if any(hw):
            info["mac"] = ":".join("%02X" % b for b in hw)
    except Exception:
        pass
    base = "/sys/class/net/" + name
    if not info["mac"]:
        m = rd(base + "/address")
        if m and m != "00:00:00:00:00:00":
            info["mac"] = m.upper()
    car = rd_int(base + "/carrier")
    if car is not None:
        info["carrier"] = bool(car)
    sp = rd_int(base + "/speed")
    if sp is not None and sp > 0:
        info["speed"] = sp
    info["duplex"] = rd(base + "/duplex")
    info["carrier_changes"] = rd_int(base + "/carrier_changes")
    for k in ("rx_crc_errors", "rx_errors", "tx_errors", "rx_dropped", "rx_bytes", "tx_bytes"):
        info[k] = rd_int(base + "/statistics/" + k)
    if gws:
        info["gateway"] = gws.get(name)
    return info


def all_ifaces():
    fb = _ip_cmd_addrs()
    gws = gateways()
    return [iface_info(n, fb, gws) for n in list_ifnames()]


SELECTED_IFACE = None  # tarjeta elegida por el usuario (None = automática)


def eth_iface(ifaces=None):
    ifaces = ifaces if ifaces is not None else all_ifaces()
    if SELECTED_IFACE:
        sel = [i for i in ifaces if i["name"] == SELECTED_IFACE]
        if sel:
            return sel[0]
    eths = [i for i in ifaces if i["kind"] == "ethernet"]
    eths.sort(key=lambda i: (i["ip"] is None, not i["carrier"]))
    return eths[0] if eths else None


def work_iface(ifaces=None):
    """Interfaz con la que trabajar: Ethernet con IP; si no hay cable, el Wi-Fi."""
    ifaces = ifaces if ifaces is not None else all_ifaces()
    eth = eth_iface(ifaces)
    if eth and eth.get("ip") and eth.get("carrier") is not False:
        return eth
    wifi = [i for i in ifaces if i["kind"] == "wifi" and i["ip"]]
    return wifi[0] if wifi else eth


def default_src_ip():
    try:
        s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        s.connect(("10.255.255.255", 1))
        ip = s.getsockname()[0]
        s.close()
        return ip
    except Exception:
        return None


# ---------------------------------------------------------------- vecinos (MAC)


def neighbors():
    res = {}
    for line in run(["ip", "neigh"]).splitlines():
        m = re.match(r"([\d.]+) dev \S+ lladdr ([0-9a-fA-F:]{17})", line)
        if m:
            res[m.group(1)] = m.group(2).upper()
    if not res:
        txt = rd("/proc/net/arp") or ""
        for line in txt.splitlines()[1:]:
            p = line.split()
            if len(p) >= 4 and p[3] != "00:00:00:00:00:00":
                res[p[0]] = p[3].upper()
    return res


# ---------------------------------------------------------------- ICMP / ping


def _csum(b):
    if len(b) % 2:
        b += b"\0"
    s = sum(struct.unpack("!%dH" % (len(b) // 2), b))
    s = (s >> 16) + (s & 0xFFFF)
    s += s >> 16
    return (~s) & 0xFFFF


def _icmp_pkt(ident, seq, payload):
    h = struct.pack("!BBHHH", 8, 0, 0, ident, seq)
    c = _csum(h + payload)
    return struct.pack("!BBHHH", 8, 0, c, ident, seq) + payload


def _icmp_socket():
    return socket.socket(socket.AF_INET, socket.SOCK_DGRAM, socket.IPPROTO_ICMP)


def icmp_available():
    try:
        _icmp_socket().close()
        return True
    except Exception:
        return False


ICMP_SOCK = icmp_available()


def _ping_many_sock(ips, timeout, size, spacing):
    res = {ip: None for ip in ips}
    sock = _icmp_socket()
    sock.setblocking(False)
    try:
        sock.setsockopt(socket.SOL_SOCKET, socket.SO_RCVBUF, 1 << 20)
    except Exception:
        pass
    payload = (b"CCTV-TESTER-" * (size // 12 + 1))[:size]
    ident = random.randint(1, 0xFFFF)
    sent, seqof, pending = {}, {}, set(ips)
    idx, next_send, deadline = 0, time.monotonic(), None
    try:
        while True:
            now = time.monotonic()
            if idx < len(ips) and now >= next_send:
                ip = ips[idx]
                seq = idx & 0xFFFF
                try:
                    sent[ip] = time.monotonic()
                    sock.sendto(_icmp_pkt(ident, seq, payload), (ip, 0))
                    seqof[ip] = seq
                except OSError:
                    pending.discard(ip)
                idx += 1
                next_send = now + spacing
                if idx == len(ips):
                    deadline = time.monotonic() + timeout
                continue
            if idx >= len(ips) and (not pending or now >= deadline):
                break
            wait = (next_send - now) if idx < len(ips) else (deadline - now)
            r, _, _ = select.select([sock], [], [], max(0.0, min(wait, 0.05)))
            if not r:
                continue
            while True:
                try:
                    data, addr = sock.recvfrom(65535)
                except (BlockingIOError, InterruptedError):
                    break
                except OSError:
                    continue
                t = time.monotonic()
                if len(data) < 8 or data[0] != 0:
                    continue
                ip = addr[0]
                seq = struct.unpack("!H", data[6:8])[0]
                if ip in pending and seqof.get(ip) == seq:
                    res[ip] = round((t - sent[ip]) * 1000, 2)
                    pending.discard(ip)
    finally:
        sock.close()
    return res


def _ping_one_proc(ip, timeout, size):
    w = str(max(1, int(round(timeout + 0.49))))
    out = run(["ping", "-n", "-c", "1", "-W", w, "-s", str(size), ip], timeout=timeout + 3)
    m = re.search(r"time[=<]\s*([\d.]+)", out)
    return float(m.group(1)) if m else None


def ping_many(ips, timeout=1.0, size=32, spacing=0.002):
    """Devuelve {ip: rtt_ms o None}."""
    if not ips:
        return {}
    if ICMP_SOCK:
        try:
            return _ping_many_sock(ips, timeout, size, spacing)
        except PermissionError:
            pass
    with ThreadPoolExecutor(max_workers=min(64, len(ips))) as ex:
        return dict(zip(ips, ex.map(lambda ip: _ping_one_proc(ip, timeout, size), ips)))


def parse_targets(spec, limit=4096):
    ips = []
    for part in re.split(r"[,\s;]+", (spec or "").strip()):
        if not part:
            continue
        if "/" in part:
            net = ipaddress.IPv4Network(part, strict=False)
            hosts = list(net.hosts()) if net.num_addresses > 2 else list(net)
            ips += [str(h) for h in hosts]
        elif "-" in part:
            a, b = part.split("-", 1)
            start = ipaddress.IPv4Address(a)
            if "." in b:
                end = ipaddress.IPv4Address(b)
            else:
                end = ipaddress.IPv4Address(".".join(a.split(".")[:3] + [b]))
            if int(end) < int(start):
                start, end = end, start
            if int(end) - int(start) > limit:
                raise ValueError("Rango demasiado grande (máx. %d IPs)" % limit)
            ips += [str(ipaddress.IPv4Address(i)) for i in range(int(start), int(end) + 1)]
        else:
            ips.append(str(ipaddress.IPv4Address(part)))
        if len(ips) > limit:
            raise ValueError("Demasiadas IPs (máx. %d)" % limit)
    seen, out = set(), []
    for ip in ips:
        if ip not in seen:
            seen.add(ip)
            out.append(ip)
    return out


# ---------------------------------------------------------------- puertos

PORTS = {
    21: "FTP", 22: "SSH", 23: "Telnet", 25: "SMTP", 53: "DNS", 80: "HTTP (web)", 81: "HTTP alt",
    85: "HTTP alt", 88: "HTTP alt", 443: "HTTPS (web)", 445: "SMB", 554: "RTSP (vídeo)",
    1935: "RTMP", 2000: "Hik/varios", 3389: "RDP", 5000: "HTTP/UPnP", 5001: "HTTPS alt",
    5060: "SIP", 6036: "Uniview SDK", 7001: "HTTP alt", 8000: "Hikvision SDK (iVMS)",
    8001: "HTTP alt", 8080: "HTTP alt", 8081: "HTTP alt", 8086: "HTTP alt", 8088: "HTTP alt",
    8200: "Hik ISAPI/alt", 8443: "HTTPS alt", 8554: "RTSP alt", 8888: "HTTP alt",
    8899: "ONVIF (XMeye)", 9000: "Varios NVR", 9010: "Hik streaming", 9530: "Telnet XMeye",
    10554: "RTSP alt", 34567: "XMeye / DVR chino", 34599: "XMeye", 37777: "Dahua TCP (SmartPSS)",
    37778: "Dahua UDP/alt", 37810: "Dahua búsqueda", 49152: "UPnP",
}
QUICK_PORTS = [80, 443, 554, 8000, 37777, 34567, 8899]
HTTP_PORTS = {80, 81, 85, 88, 443, 5000, 5001, 7001, 8001, 8080, 8081, 8086, 8088, 8200, 8443, 8888}
RTSP_PORTS = {554, 8554, 10554}


def tcp_open(ip, port, timeout=0.8):
    try:
        with socket.create_connection((ip, port), timeout=timeout):
            return True
    except Exception:
        return False


def http_banner(ip, port):
    tls = port in (443, 5001, 8443)
    try:
        if tls:
            import ssl
            ctx = ssl.create_default_context()
            ctx.check_hostname = False
            ctx.verify_mode = ssl.CERT_NONE
            raw = socket.create_connection((ip, port), timeout=2)
            s = ctx.wrap_socket(raw, server_hostname=ip)
        else:
            s = socket.create_connection((ip, port), timeout=2)
        s.settimeout(2)
        s.sendall(("GET / HTTP/1.0\r\nHost: %s\r\nUser-Agent: CCTV-Tester\r\n\r\n" % ip).encode())
        data = b""
        t0 = time.time()
        while len(data) < 16384 and time.time() - t0 < 2.5:
            try:
                chunk = s.recv(4096)
            except Exception:
                break
            if not chunk:
                break
            data += chunk
        s.close()
        txt = data.decode("latin-1", "replace")
        status = txt.split("\r\n", 1)[0][:60]
        server = re.search(r"(?im)^server:\s*(.+)$", txt)
        title = re.search(r"(?is)<title>(.*?)</title>", txt)
        loc = re.search(r"(?im)^location:\s*(.+)$", txt)
        parts = [status]
        if server:
            parts.append("Server: " + server.group(1).strip()[:60])
        if title and title.group(1).strip():
            parts.append("Título: " + re.sub(r"\s+", " ", title.group(1)).strip()[:60])
        if loc:
            parts.append("→ " + loc.group(1).strip()[:60])
        return " · ".join(parts)
    except Exception as e:
        return ""


def rtsp_banner(ip, port):
    try:
        s = socket.create_connection((ip, port), timeout=2)
        s.settimeout(2)
        s.sendall(("OPTIONS rtsp://%s:%d/ RTSP/1.0\r\nCSeq: 1\r\nUser-Agent: CCTV-Tester\r\n\r\n"
                   % (ip, port)).encode())
        txt = s.recv(4096).decode("latin-1", "replace")
        s.close()
        status = txt.split("\r\n", 1)[0][:50]
        server = re.search(r"(?im)^server:\s*(.+)$", txt)
        return status + (" · Server: " + server.group(1).strip()[:50] if server else "")
    except Exception:
        return ""


def port_list(spec):
    spec = (spec or "").strip().lower()
    if spec in ("", "cctv"):
        return sorted(PORTS)
    if spec == "rapido":
        return QUICK_PORTS
    ports = set()
    for part in re.split(r"[,\s]+", spec):
        if not part:
            continue
        if "-" in part:
            a, b = part.split("-", 1)
            ports.update(range(max(1, int(a)), min(65535, int(b)) + 1))
        else:
            ports.add(int(part))
    if len(ports) > 20000:
        raise ValueError("Demasiados puertos (máx. 20000)")
    return sorted(p for p in ports if 0 < p < 65536)


def scan_ports(ip, ports, timeout=0.8, banners=True):
    with ThreadPoolExecutor(max_workers=min(128, max(1, len(ports)))) as ex:
        flags = list(ex.map(lambda p: tcp_open(ip, p, timeout), ports))
    open_ports = [p for p, f in zip(ports, flags) if f]
    out = []
    for p in open_ports:
        b = ""
        if banners:
            if p in HTTP_PORTS:
                b = http_banner(ip, p)
            elif p in RTSP_PORTS:
                b = rtsp_banner(ip, p)
        out.append({"port": p, "service": PORTS.get(p, ""), "banner": b})
    return out


# ---------------------------------------------------------------- escáner continuo


class Scanner:
    def __init__(self):
        self.lock = threading.Lock()
        self.hosts = {}
        self.order = []
        self.running = False
        self.cycle = 0
        self.cfg = {}
        self.stop_ev = threading.Event()
        self.thread = None
        self.last_cycle_ms = None
        self.error = None
        self.events = []

    def start(self, spec, continuous=True, interval=5.0, timeout=1.0, ports=True, size=32):
        ips = parse_targets(spec)
        if not ips:
            raise ValueError("Indica un rango de IPs")
        self.stop()
        with self.lock:
            self.order = ips
            self.hosts = {ip: self._blank(ip) for ip in ips}
            self.cycle = 0
            self.error = None
            self.events = []
            self.cfg = dict(spec=spec, continuous=bool(continuous), interval=min(3600.0, max(1.0, float(interval))),
                            timeout=min(5.0, max(0.2, float(timeout))), ports=bool(ports),
                            size=min(1472, max(0, int(size))))
        self.stop_ev = threading.Event()
        self.running = True
        self.thread = threading.Thread(target=self._loop, daemon=True)
        self.thread.start()

    @staticmethod
    def _blank(ip):
        return dict(ip=ip, up=None, rtt=None, min=None, max=None, sum=0.0, sent=0, recv=0,
                    fails_row=0, ok_row=0, max_fail_row=0, last_up=None, last_down=None, changes=0, mac="", vendor="",
                    ports=None, name="")

    def stop(self):
        self.stop_ev.set()
        if self.thread and self.thread.is_alive() and threading.current_thread() is not self.thread:
            self.thread.join(timeout=8)
        self.running = False

    def _loop(self):
        try:
            while not self.stop_ev.is_set():
                t0 = time.monotonic()
                cfg = self.cfg
                res = ping_many(self.order, cfg["timeout"], cfg["size"])
                now = time.time()
                neigh = neighbors()
                newly_up = []
                with self.lock:
                    for ip, rtt in res.items():
                        h = self.hosts.get(ip)
                        if h is None:
                            continue
                        h["sent"] += 1
                        was = h["up"]
                        if rtt is not None:
                            h["recv"] += 1
                            h["rtt"] = rtt
                            h["sum"] += rtt
                            h["min"] = rtt if h["min"] is None else min(h["min"], rtt)
                            h["max"] = rtt if h["max"] is None else max(h["max"], rtt)
                            h["up"] = True
                            h["fails_row"] = 0
                            h["ok_row"] += 1
                            h["last_up"] = now
                            if h["ports"] is None and cfg["ports"]:
                                newly_up.append(ip)
                        else:
                            h["rtt"] = None
                            h["fails_row"] += 1
                            h["ok_row"] = 0
                            if h["recv"] > 0:
                                h["max_fail_row"] = max(h["max_fail_row"], h["fails_row"])
                            if h["recv"] > 0:
                                h["last_down"] = now if was else h["last_down"]
                            h["up"] = False
                        if was is not None and was != h["up"]:
                            h["changes"] += 1
                            self.events.append(dict(t=now, ip=ip, ev="up" if h["up"] else "down",
                                                    name=h.get("name") or h.get("vendor") or ""))
                            if len(self.events) > 1000:
                                self.events = self.events[-1000:]
                        mac = neigh.get(ip)
                        if mac:
                            h["mac"] = mac
                            h["vendor"] = vendor_of(mac)
                        d = DISCOVERED.get(ip)
                        if d:
                            h["name"] = d.get("model") or d.get("name") or ""
                            if not h["mac"] and d.get("mac"):
                                h["mac"] = d["mac"]
                                h["vendor"] = vendor_of(d["mac"]) or d.get("vendor", "")
                    self.cycle += 1
                if newly_up:
                    with ThreadPoolExecutor(max_workers=16) as ex:
                        pr = list(ex.map(lambda ip: [p for p in QUICK_PORTS if tcp_open(ip, p, 0.5)],
                                         newly_up))
                    with self.lock:
                        for ip, ps in zip(newly_up, pr):
                            if ip in self.hosts:
                                self.hosts[ip]["ports"] = ps
                self.last_cycle_ms = int((time.monotonic() - t0) * 1000)
                if not cfg["continuous"]:
                    break
                self.stop_ev.wait(max(0.0, cfg["interval"] - (time.monotonic() - t0)))
        except Exception as e:
            self.error = str(e)
        finally:
            self.running = False

    def snapshot(self):
        with self.lock:
            hs = []
            for ip in self.order:
                h = dict(self.hosts[ip])
                h["avg"] = round(h["sum"] / h["recv"], 2) if h["recv"] else None
                h["loss"] = round(100.0 * (h["sent"] - h["recv"]) / h["sent"], 1) if h["sent"] else None
                del h["sum"]
                hs.append(h)
            return dict(running=self.running, cycle=self.cycle, cfg=self.cfg, hosts=hs,
                        last_cycle_ms=self.last_cycle_ms, error=self.error, events=list(self.events))


SCANNER = Scanner()


# ---------------------------------------------------------------- ping continuo


class PingMonitor:
    def __init__(self):
        self.lock = threading.Lock()
        self.samples = []
        self.running = False
        self.cfg = {}
        self.stop_ev = threading.Event()
        self.thread = None
        self.seq = 0
        self.c0 = None
        self.t_start = None

    def start(self, host, size=32, interval=1.0, duration=0, timeout=1.0):
        host = host.strip()
        ip = socket.gethostbyname(host)
        self.stop()
        eth = eth_iface()
        self.c0 = self._counters(eth)
        with self.lock:
            self.samples = []
            self.seq = 0
            self.cfg = dict(host=host, ip=ip, size=min(65000, max(0, int(size))),
                            interval=max(0.02, float(interval)), duration=max(0, float(duration)),
                            timeout=max(0.2, float(timeout)), iface=eth["name"] if eth else None)
        self.t_start = time.time()
        self.stop_ev = threading.Event()
        self.running = True
        self.thread = threading.Thread(target=self._loop, daemon=True)
        self.thread.start()

    @staticmethod
    def _counters(eth):
        if not eth:
            return None
        return {k: eth.get(k) for k in ("rx_crc_errors", "rx_errors", "tx_errors", "rx_dropped",
                                        "carrier_changes")}

    def stop(self):
        self.stop_ev.set()
        if self.thread and self.thread.is_alive() and threading.current_thread() is not self.thread:
            self.thread.join(timeout=5)
        self.running = False

    def _loop(self):
        try:
            cfg = self.cfg
            while not self.stop_ev.is_set():
                t0 = time.monotonic()
                rtt = ping_many([cfg["ip"]], cfg["timeout"], cfg["size"]).get(cfg["ip"])
                with self.lock:
                    self.seq += 1
                    self.samples.append((self.seq, round(time.time() - self.t_start, 2), rtt))
                    if len(self.samples) > 20000:
                        self.samples = self.samples[-20000:]
                if cfg["duration"] and time.time() - self.t_start >= cfg["duration"]:
                    break
                self.stop_ev.wait(max(0.0, cfg["interval"] - (time.monotonic() - t0)))
        finally:
            self.running = False

    def snapshot(self, since=0):
        eth = eth_iface()
        c1 = self._counters(eth)
        delta = None
        if self.c0 and c1:
            delta = {k: (c1[k] - self.c0[k]) if (c1[k] is not None and self.c0[k] is not None) else None
                     for k in c1}
        with self.lock:
            s = self.samples
            ok = [x[2] for x in s if x[2] is not None]
            jit = None
            if len(ok) > 1:
                jit = round(sum(abs(ok[i] - ok[i - 1]) for i in range(1, len(ok))) / (len(ok) - 1), 2)
            stats = dict(sent=len(s), recv=len(ok),
                         loss=round(100.0 * (len(s) - len(ok)) / len(s), 2) if s else None,
                         min=min(ok) if ok else None, max=max(ok) if ok else None,
                         avg=round(sum(ok) / len(ok), 2) if ok else None, jitter=jit)
            new = [x for x in s if x[0] > since]
            if len(new) > 2000:
                new = new[-2000:]
        return dict(running=self.running, cfg=self.cfg, stats=stats, samples=new,
                    elapsed=round(time.time() - self.t_start, 1) if self.t_start else 0,
                    counters=delta, link=eth and dict(speed=eth["speed"], carrier=eth["carrier"],
                                                      duplex=eth["duplex"]))


PINGER = PingMonitor()


# ---------------------------------------------------------------- descubrimiento

DISCOVERED = {}

WSD_PROBE = (
    '<?xml version="1.0" encoding="UTF-8"?>'
    '<e:Envelope xmlns:e="http://www.w3.org/2003/05/soap-envelope" '
    'xmlns:w="http://schemas.xmlsoap.org/ws/2004/08/addressing" '
    'xmlns:d="http://schemas.xmlsoap.org/ws/2005/04/discovery" '
    'xmlns:dn="http://www.onvif.org/ver10/network/wsdl" '
    'xmlns:tds="http://www.onvif.org/ver10/device/wsdl">'
    '<e:Header><w:MessageID>uuid:{mid}</w:MessageID>'
    '<w:To e:mustUnderstand="true">urn:schemas-xmlsoap-org:ws:2005:04:discovery</w:To>'
    '<w:Action e:mustUnderstand="true">http://schemas.xmlsoap.org/ws/2005/04/discovery/Probe</w:Action>'
    '</e:Header><e:Body><d:Probe>{types}</d:Probe></e:Body></e:Envelope>')

SADP_PROBE = ('<?xml version="1.0" encoding="utf-8"?><Probe><Uuid>{u}</Uuid>'
              '<Types>inquiry</Types></Probe>')


def _tag(txt, name):
    m = re.search(r"<(?:\w+:)?%s[^>]*>(.*?)</(?:\w+:)?%s>" % (name, name), txt, re.S)
    return m.group(1).strip() if m else ""


def _parse_onvif(txt, src):
    if "ProbeMatch" not in txt:
        return None
    xaddrs = _tag(txt, "XAddrs").split()
    scopes = _tag(txt, "Scopes").split()
    types = _tag(txt, "Types")
    # WS-Discovery también lo contestan impresoras y PCs Windows: solo vale si es ONVIF de verdad
    is_onvif = (any(sc.lower().startswith("onvif://www.onvif.org") for sc in scopes)
                or re.search(r"NetworkVideo|onvif", types, re.I)
                or any("onvif" in x.lower() for x in xaddrs))
    if not is_onvif or re.search(r"Print|Scan", types, re.I):
        return None
    d = {"source": ["ONVIF"], "xaddrs": xaddrs}
    for sc in scopes:
        m = re.match(r"onvif://www\.onvif\.org/(\w+)/(.+)", sc)
        if not m:
            continue
        k, v = m.group(1).lower(), unquote(m.group(2))
        if k == "name":
            d["name"] = v
        elif k == "hardware":
            d["model"] = v
        elif k == "mac":
            d["mac"] = norm_mac(v)
        elif k == "location" and "/" not in v:
            d.setdefault("location", v)
        elif k == "type" and v.lower() in ("nvr", "dvr", "video_encoder", "network_video_transmitter", "ptz"):
            d.setdefault("types", []).append(v)
    ip4 = None
    for x in xaddrs:
        host = urlparse(x).hostname or ""
        try:
            if ipaddress.ip_address(host).version == 4:
                ip4 = host
                break
        except ValueError:
            pass
    if not ip4 and ":" not in src:
        ip4 = src
    d["ip"] = ip4
    if ":" in src:
        d["ipv6"] = src.split("%")[0]
    if xaddrs:
        d["onvif_url"] = next((x for x in xaddrs if ip4 and ip4 in x), xaddrs[0])
    return d


def _parse_sadp(txt, src):
    if "<ProbeMatch" not in txt and "<IPv4Address>" not in txt:
        return None
    if "<Types>inquiry</Types>" in txt and "<IPv4Address>" not in txt:
        return None
    act = _tag(txt, "Activated").lower()
    d = {"source": ["SADP"], "vendor": "Hikvision",
         "ip": _tag(txt, "IPv4Address") or src,
         "mac": norm_mac(_tag(txt, "MAC")),
         "model": _tag(txt, "DeviceDescription"),
         "serial": _tag(txt, "DeviceSN"),
         "fw": (_tag(txt, "SoftwareVersion") + " " + _tag(txt, "DSPVersion")).strip(),
         "mask": _tag(txt, "IPv4SubnetMask"), "gateway": _tag(txt, "IPv4Gateway"),
         "dhcp": _tag(txt, "DHCP").lower() == "true",
         "http_port": _tag(txt, "HttpPort"), "sdk_port": _tag(txt, "CommandPort"),
         "activated": None if not act else act == "true",
         "channels": _tag(txt, "DigitalChannelNum") or _tag(txt, "AnalogChannelNum"),
         "device_type": _tag(txt, "DeviceType")}
    return d


def _merge(results, d):
    """results: lista. Une por MAC; si a uno le falta la MAC, une por IP."""
    if not d or not (d.get("ip") or d.get("ipv6")):
        return
    cur = None
    for r in results:
        if d.get("mac") and r.get("mac"):
            if d["mac"] == r["mac"]:
                cur = r
                break
        elif d.get("ip") and d.get("ip") == r.get("ip"):
            cur = r
            break
        elif d.get("ipv6") and d.get("ipv6") == r.get("ipv6"):
            cur = r
            break
    if not cur:
        results.append(d)
        return
    for k, v in d.items():
        if k == "source":
            cur["source"] = sorted(set(cur["source"]) | set(v))
        elif k == "activated":
            if v is not None and cur.get(k) is None:
                cur[k] = v
        elif v not in (None, "", []) and not cur.get(k):
            cur[k] = v


FACTORY_IPS = {"192.168.1.64": "Hikvision", "192.168.1.108": "Dahua", "192.168.1.13": "Uniview",
               "192.168.0.90": "Axis", "192.168.1.10": "XMeye/genérica", "192.168.0.64": "Hikvision (antigua)",
               "192.0.0.64": "Hikvision (antigua)", "192.168.1.168": "genérica", "192.168.0.100": "genérica"}


def _dhip(payload):
    b = json.dumps(payload).encode()
    return struct.pack("<I4sIIIIII", 0x20, b"DHIP", 0, 0, len(b), 0, len(b), 0) + b


def _parse_dahua(data, src):
    i = data.find(b"{")
    if i < 0:
        return None
    try:
        j = json.loads(data[i:].decode("utf-8", "replace").rstrip("\x00"))
    except ValueError:
        return None
    if j.get("method") == "DHDiscover.search":
        return None
    info = (j.get("params") or {}).get("deviceInfo") or {}
    if not info:
        return None
    v4 = info.get("IPv4Address") or {}
    # Init (como byInitStatus del SDK): bits 0-1 -> 1 = sin inicializar, 2 = inicializado, 0 = no aplica
    act = None
    try:
        st = int(info.get("Init")) & 3
        act = {1: False, 2: True}.get(st)
    except (TypeError, ValueError):
        pass
    return {"source": ["Dahua"], "activated": act, "vendor": info.get("Vendor") or "Dahua",
            "ip": v4.get("IPAddress") or src, "mask": v4.get("SubnetMask", ""),
            "gateway": v4.get("DefaultGateway", ""), "dhcp": bool(v4.get("DhcpEnable")),
            "mac": norm_mac(info.get("Mac", "")), "model": info.get("DeviceType") or info.get("DeviceClass", ""),
            "serial": info.get("SerialNo", ""), "fw": info.get("Version", ""),
            "http_port": str(info.get("HttpPort") or ""), "sdk_port": str(info.get("Port") or "")}


XM_PROBE = bytes([0xFF, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0xFA, 0x05, 0, 0, 0, 0, 0, 0])


def _xm_ip(h):
    try:
        n = int(h, 16)
        return socket.inet_ntoa(struct.pack("<I", n))
    except (TypeError, ValueError):
        return ""


def _parse_xmeye(data, src):
    i = data.find(b"{")
    if i < 0:
        return None
    try:
        j = json.loads(data[i:].decode("utf-8", "replace").rstrip("\x00").strip())
    except ValueError:
        return None
    n = j.get("NetWork.NetCommon") or {}
    if not n:
        return None
    return {"source": ["XMeye"], "vendor": "Xiongmai (XMeye)", "ip": _xm_ip(n.get("HostIP")) or src,
            "mask": _xm_ip(n.get("Submask")), "gateway": _xm_ip(n.get("GateWay")),
            "mac": norm_mac(n.get("MAC", "")), "model": n.get("HostName", ""), "serial": n.get("SN", ""),
            "http_port": str(n.get("HttpPort") or ""), "sdk_port": str(n.get("TCPPort") or "")}


SSDP_MSEARCH = ("M-SEARCH * HTTP/1.1\r\nHOST: 239.255.255.250:1900\r\nMAN: \"ssdp:discover\"\r\n"
                "MX: 2\r\nST: ssdp:all\r\n\r\n").encode()


def _parse_ssdp(data, src):
    txt = data.decode("latin-1", "replace")
    if txt.startswith("M-SEARCH"):
        return None
    loc = re.search(r"(?im)^location:\s*(\S+)", txt)
    srv = re.search(r"(?im)^server:\s*(.+)$", txt)
    ip = src
    if loc:
        h = urlparse(loc.group(1)).hostname
        if h and re.match(r"^\d+\.\d+\.\d+\.\d+$", h):
            ip = h
    d = {"source": ["UPnP"], "ip": ip, "upnp_url": loc.group(1) if loc else "",
         "server": srv.group(1).strip()[:80] if srv else ""}
    return d


def _upnp_details(d):
    try:
        opener = urllib.request.build_opener(urllib.request.ProxyHandler({}))
        with opener.open(d["upnp_url"], timeout=1.5) as r:
            x = r.read(65536).decode("utf-8", "replace")
        for k, t in (("model", "modelName"), ("name", "friendlyName"), ("vendor", "manufacturer"),
                     ("serial", "serialNumber")):
            v = _tag(x, t)
            if v and not d.get(k):
                d[k] = v
    except Exception:
        pass


def _mac_from_ll(addr):
    """MAC a partir de una IPv6 link-local EUI-64 (fe80::xxxx:xxff:fexx:xxxx)."""
    try:
        b = socket.inet_pton(socket.AF_INET6, addr.split("%")[0])
    except OSError:
        return ""
    if b[11] == 0xFF and b[12] == 0xFE:
        return ":".join("%02X" % x for x in (b[8] ^ 0x02, b[9], b[10], b[13], b[14], b[15]))
    return ""


def discover(wait=3.5):
    eth = work_iface()
    src = (eth or {}).get("ip") or default_src_ip()
    ifindex = (eth or {}).get("index")
    socks, kinds, errors = [], {}, []

    def add(s, kind):
        s.setblocking(False)
        socks.append(s)
        kinds[s] = kind

    def mcast_listener(group, port, kind):
        """Socket que escucha un grupo multicast (las respuestas llegan aunque la cámara esté en otra subred)."""
        s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        s.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
        try:
            s.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEPORT, 1)
        except (AttributeError, OSError):
            pass
        s.setsockopt(socket.SOL_SOCKET, socket.SO_BROADCAST, 1)
        try:
            s.bind(("", port))
            s.setsockopt(socket.IPPROTO_IP, socket.IP_ADD_MEMBERSHIP,
                         socket.inet_aton(group) + socket.inet_aton(src or "0.0.0.0"))
        except OSError:
            s.close()
            s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
            s.setsockopt(socket.SOL_SOCKET, socket.SO_BROADCAST, 1)
            s.bind((src or "", 0))
        if src:
            try:
                s.setsockopt(socket.IPPROTO_IP, socket.IP_MULTICAST_IF, socket.inet_aton(src))
            except OSError:
                pass
        s.setsockopt(socket.IPPROTO_IP, socket.IP_MULTICAST_LOOP, 0)
        s.setsockopt(socket.IPPROTO_IP, socket.IP_MULTICAST_TTL, 2)
        add(s, kind)
        return s

    types = ["<d:Types>dn:NetworkVideoTransmitter</d:Types>", "<d:Types>tds:Device</d:Types>", ""]
    bcast = "255.255.255.255"

    def send_all(first):
        for s in list(socks):
            k = kinds[s]
            try:
                if k == "onvif" and s.family == socket.AF_INET:
                    for t in (types if first else types[:1]):
                        s.sendto(WSD_PROBE.format(mid=uuid.uuid4(), types=t).encode(), ("239.255.255.250", 3702))
                elif k == "onvif":
                    for t in (types if first else types[:1]):
                        s.sendto(WSD_PROBE.format(mid=uuid.uuid4(), types=t).encode(), ("ff02::c", 3702, 0, ifindex))
                elif k == "sadp":
                    s.sendto(SADP_PROBE.format(u=str(uuid.uuid4()).upper()).encode(), ("239.255.255.250", 37020))
                elif k == "dahua":
                    pk = _dhip({"method": "DHDiscover.search", "params": {"mac": "", "uni": 1}})
                    s.sendto(pk, ("239.255.255.251", 37810))
                    s.sendto(pk, (bcast, 37810))
                elif k == "xmeye":
                    s.sendto(XM_PROBE, (bcast, 34569))
                elif k == "ssdp":
                    s.sendto(SSDP_MSEARCH, ("239.255.255.250", 1900))
                elif k == "icmp6":
                    s.sendto(struct.pack("!BBHHH", 128, 0, 0, 0, 1) + b"PULSEPING", ("ff02::1", 0, 0, ifindex))
            except OSError as e:
                if first:
                    errors.append("%s: %s" % (k, e))

    if src:
        try:
            s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
            s.setsockopt(socket.IPPROTO_IP, socket.IP_MULTICAST_TTL, 2)
            try:
                s.setsockopt(socket.IPPROTO_IP, socket.IP_MULTICAST_IF, socket.inet_aton(src))
            except OSError:
                pass
            s.bind((src, 0))
            add(s, "onvif")
        except OSError as e:
            errors.append("ONVIF IPv4: %s" % e)
        for group, port, kind in (("239.255.255.250", 37020, "sadp"), ("239.255.255.251", 37810, "dahua"),
                                  ("239.255.255.250", 1900, "ssdp")):
            try:
                mcast_listener(group, port, kind)
            except OSError as e:
                errors.append("%s: %s" % (kind, e))
        try:
            x = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
            x.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
            x.setsockopt(socket.SOL_SOCKET, socket.SO_BROADCAST, 1)
            try:
                x.bind(("", 34569))
            except OSError:
                x.close()
                x = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
                x.setsockopt(socket.SOL_SOCKET, socket.SO_BROADCAST, 1)
                x.bind(("", 0))
            add(x, "xmeye")
        except OSError as e:
            errors.append("XMeye: %s" % e)
    if ifindex:
        try:
            s6 = socket.socket(socket.AF_INET6, socket.SOCK_DGRAM)
            s6.setsockopt(socket.IPPROTO_IPV6, socket.IPV6_MULTICAST_IF, struct.pack("I", ifindex))
            s6.setsockopt(socket.IPPROTO_IPV6, socket.IPV6_MULTICAST_HOPS, 1)
            s6.bind(("::", 0))
            add(s6, "onvif")
        except OSError as e:
            errors.append("ONVIF IPv6: %s" % e)
        try:
            p6 = socket.socket(socket.AF_INET6, socket.SOCK_DGRAM, socket.IPPROTO_ICMPV6)
            p6.setsockopt(socket.IPPROTO_IPV6, socket.IPV6_MULTICAST_IF, struct.pack("I", ifindex))
            p6.setsockopt(socket.IPPROTO_IPV6, socket.IPV6_MULTICAST_HOPS, 1)
            add(p6, "icmp6")
        except OSError as e:
            errors.append("IPv6 ping: %s" % e)

    my_macs = {i.get("mac") for i in all_ifaces() if i.get("mac")}
    results, v6only = [], []
    send_all(True)
    end = time.monotonic() + wait
    resent = False
    while socks and time.monotonic() < end:
        if not resent and time.monotonic() > end - wait / 2:
            resent = True
            send_all(False)
        r, _, _ = select.select(socks, [], [], 0.2)
        for s in r:
            while True:
                try:
                    data, addr = s.recvfrom(65535)
                except (BlockingIOError, InterruptedError):
                    break
                except OSError:
                    break
                k = kinds[s]
                ip = addr[0]
                if k == "icmp6":
                    if len(data) >= 1 and data[0] == 129:
                        mac = _mac_from_ll(ip)
                        if mac not in my_macs:
                            v6only.append({"source": ["IPv6"], "ipv6": ip.split("%")[0], "mac": mac})
                    continue
                if k == "sadp":
                    d = _parse_sadp(data.decode("utf-8", "replace"), ip)
                elif k == "dahua":
                    d = _parse_dahua(data, ip)
                elif k == "xmeye":
                    d = _parse_xmeye(data, ip)
                elif k == "ssdp":
                    d = _parse_ssdp(data, ip)
                else:
                    d = _parse_onvif(data.decode("utf-8", "replace"), ip)
                if d and d.get("ip") == src and k != "onvif":
                    continue
                _merge(results, d)
    for s in socks:
        s.close()
    for d in v6only:
        _merge_v6(results, d)

    net = None
    if eth and eth.get("ip") and eth.get("prefix"):
        net = ipaddress.IPv4Network("%s/%d" % (eth["ip"], eth["prefix"]), strict=False)
    neigh = neighbors()
    # detalles UPnP (modelo/fabricante) solo de los que se pueden alcanzar
    reach = [d for d in results if d.get("upnp_url") and net and d.get("ip")
             and _in_net(d["ip"], net) and not d.get("model")]
    if reach:
        with ThreadPoolExecutor(max_workers=8) as ex:
            list(ex.map(_upnp_details, reach))
    ipcount = {}
    for d in results:
        if d.get("ip"):
            ipcount[d["ip"]] = ipcount.get(d["ip"], 0) + 1
    out = []
    for d in results:
        d["dup_ip"] = ipcount.get(d.get("ip"), 0) > 1
        d["factory_ip"] = FACTORY_IPS.get(d.get("ip"), "")
        if not d.get("mac") and d.get("ip") in neigh and not d["dup_ip"]:
            d["mac"] = neigh[d["ip"]]
        d["vendor"] = d.get("vendor") or vendor_of(d.get("mac")) or _guess_vendor(d)
        d["same_subnet"] = _in_net(d["ip"], net) if (net and d.get("ip")) else None
        if d.get("ip") and d.get("mask"):
            try:
                d["net"] = str(ipaddress.IPv4Network("%s/%s" % (d["ip"], d["mask"]), strict=False))
            except ValueError:
                pass
        if d.get("ip"):
            DISCOVERED[d["ip"]] = d
        out.append(d)
    out.sort(key=lambda d: (d.get("ip") is None, tuple(int(x) for x in d["ip"].split(".")) if d.get("ip") else (0,)))
    nets = sorted({d["net"] if d.get("net") else (".".join(d["ip"].split(".")[:3]) + ".0/24")
                   for d in out if d.get("ip") and d.get("same_subnet") is False})
    return dict(devices=out, errors=errors, src=src, iface=(eth or {}).get("name"), other_nets=nets,
                my_net=str(net) if net else None)


def _in_net(ip, net):
    try:
        return ipaddress.IPv4Address(ip) in net
    except ValueError:
        return None


def _merge_v6(results, d):
    for r in results:
        if (d.get("mac") and r.get("mac") == d["mac"]) or (r.get("ipv6") and r["ipv6"] == d["ipv6"]):
            r["source"] = sorted(set(r["source"]) | {"IPv6"})
            r.setdefault("ipv6", d["ipv6"])
            if not r.get("mac") and d.get("mac"):
                r["mac"] = d["mac"]
            return
    results.append(d)


# ---------------------------------------------------------------- barrido profundo (root)

DEEP_PREFIXES = ["192.168.1.", "192.168.0.", "192.168.2.", "192.168.10.", "192.168.100.", "192.168.254.",
                 "192.168.8.", "192.0.0.", "10.0.0.", "10.1.1.", "172.16.0.", "192.168.88."]


def deep_sweep(prefixes=None):
    """Con root: pone una IP temporal .253 en cada red típica, hace ping a toda la red y la quita."""
    if not has_root():
        return dict(ok=False, error="El barrido profundo necesita el móvil rooteado")
    eth = eth_iface()
    if not eth:
        return dict(ok=False, error="Sin adaptador Ethernet")
    iface = eth["name"]
    mine = set(a.split("/")[0] for a in iface_addrs(iface))
    found = []
    for p in (prefixes or DEEP_PREFIXES):
        if not re.match(r"^\d+\.\d+\.\d+\.$", p):
            continue
        tmp = p + "253"
        net = p + "0/24"
        already = any(m.startswith(p) for m in mine)
        if not already:
            su("ip addr add %s/24 dev %s && ip rule add to %s lookup main pref 5000 && "
               "ip route replace %s dev %s src %s table main" % (tmp, iface, net, net, iface, tmp))
        try:
            ips = [p + str(i) for i in range(1, 255) if p + str(i) not in mine and p + str(i) != tmp]
            res = ping_many(ips, 0.8, 32)
            for ip, rtt in res.items():
                if rtt is not None:
                    found.append(dict(ip=ip, rtt=rtt))
        finally:
            if not already:
                su("ip rule del to %s lookup main pref 5000; ip addr del %s/24 dev %s" % (net, tmp, iface))
    neigh = {}
    rc, out = su("ip neigh show dev %s" % iface)
    for line in out.splitlines():
        m = re.match(r"([\d.]+) lladdr ([0-9a-fA-F:]{17})", line)
        if m:
            neigh[m.group(1)] = m.group(2).upper()
    for f in found:
        f["mac"] = neigh.get(f["ip"], "")
        f["vendor"] = vendor_of(f["mac"])
        d = DISCOVERED.get(f["ip"])
        if d:
            f["model"] = d.get("model", "")
    return dict(ok=True, found=found, scanned=len(prefixes or DEEP_PREFIXES))


def _guess_vendor(d):
    s = " ".join(str(d.get(k, "")) for k in ("name", "model", "onvif_url", "server")).lower()
    for k, v in (("hikvision", "Hikvision"), ("hik", "Hikvision"), ("ds-", "Hikvision"), ("dahua", "Dahua"),
                 ("ipc-h", "Dahua"), ("dh-", "Dahua"), ("uniview", "Uniview"), ("ipc2", "Uniview"),
                 ("axis", "Axis"), ("hanwha", "Hanwha"), ("wisenet", "Hanwha"), ("reolink", "Reolink"),
                 ("ezviz", "Ezviz"), ("imou", "Imou"), ("vivotek", "Vivotek"), ("bosch", "Bosch"),
                 ("xm", "Xiongmai"), ("app-webs", "Hikvision"), ("dnvrs", "Hikvision")):
        if k in s:
            return v
    return ""


# ---------------------------------------------------------------- ONVIF RTSP

def _soap(url, body, user=None, pwd=None, offset=0.0, timeout=5):
    hdr = ""
    if user:
        nonce = os.urandom(16)
        created = (datetime.datetime.utcnow() + datetime.timedelta(seconds=offset)).strftime(
            "%Y-%m-%dT%H:%M:%S.000Z")
        digest = base64.b64encode(hashlib.sha1(nonce + created.encode() + (pwd or "").encode()).digest()).decode()
        hdr = ('<s:Header><Security s:mustUnderstand="1" xmlns="http://docs.oasis-open.org/wss/2004/01/'
               'oasis-200401-wss-wssecurity-secext-1.0.xsd"><UsernameToken><Username>%s</Username>'
               '<Password Type="http://docs.oasis-open.org/wss/2004/01/oasis-200401-wss-username-token-'
               'profile-1.0#PasswordDigest">%s</Password><Nonce EncodingType="http://docs.oasis-open.org/'
               'wss/2004/01/oasis-200401-wss-soap-message-security-1.0#Base64Binary">%s</Nonce>'
               '<Created xmlns="http://docs.oasis-open.org/wss/2004/01/oasis-200401-wss-wssecurity-utility-'
               '1.0.xsd">%s</Created></UsernameToken></Security></s:Header>'
               % (_xml_esc(user), digest, base64.b64encode(nonce).decode(), created))
    env = ('<?xml version="1.0" encoding="UTF-8"?><s:Envelope xmlns:s="http://www.w3.org/2003/05/'
           'soap-envelope">%s<s:Body xmlns:xsi="http://www.w3.org/2001/XMLSchema-instance" '
           'xmlns:xsd="http://www.w3.org/2001/XMLSchema">%s</s:Body></s:Envelope>' % (hdr, body))
    req = urllib.request.Request(url, data=env.encode(), headers={
        "Content-Type": "application/soap+xml; charset=utf-8"})
    opener = urllib.request.build_opener(urllib.request.ProxyHandler({}))
    try:
        with opener.open(req, timeout=timeout) as r:
            return r.status, r.read().decode("utf-8", "replace")
    except urllib.error.HTTPError as e:
        return e.code, e.read().decode("utf-8", "replace")


def _xml_esc(s):
    return s.replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;")


def onvif_streams(ip, user, pwd, url=None):
    dev = url or (DISCOVERED.get(ip, {}).get("onvif_url")) or "http://%s/onvif/device_service" % ip
    # Diferencia horaria con la cámara (la autenticación ONVIF depende de la hora)
    offset = 0.0
    try:
        st, txt = _soap(dev, '<GetSystemDateAndTime xmlns="http://www.onvif.org/ver10/device/wsdl"/>')
        utc = re.search(r"<\w*:?UTCDateTime>(.*?)</\w*:?UTCDateTime>", txt, re.S)
        if utc:
            u = utc.group(1)
            g = lambda n: int(_tag(u, n) or 0)
            cam = datetime.datetime(g("Year"), g("Month"), g("Day"), g("Hour"), g("Minute"), g("Second"))
            offset = (cam - datetime.datetime.utcnow()).total_seconds()
    except Exception:
        pass
    info = {}
    st, txt = _soap(dev, '<GetDeviceInformation xmlns="http://www.onvif.org/ver10/device/wsdl"/>',
                    user, pwd, offset)
    if st == 200:
        for k in ("Manufacturer", "Model", "FirmwareVersion", "SerialNumber"):
            info[k.lower()] = _tag(txt, k)
    elif st in (400, 401, 403, 500) and ("NotAuthorized" in txt or st == 401):
        return dict(ok=False, error="Usuario o contraseña incorrectos (o usuario ONVIF no creado en la cámara)",
                    offset=round(offset))
    st, txt = _soap(dev, '<GetCapabilities xmlns="http://www.onvif.org/ver10/device/wsdl">'
                         '<Category>Media</Category></GetCapabilities>', user, pwd, offset)
    media = None
    m = re.search(r"<\w*:?Media>.*?<\w*:?XAddr>(.*?)</\w*:?XAddr>", txt, re.S)
    if m:
        media = m.group(1).strip()
    media = media or dev
    # si la cámara anuncia otra IP (NAT / IP vieja) usamos la que respondió
    pm = urlparse(media)
    if pm.hostname and pm.hostname != ip:
        media = media.replace(pm.hostname, ip, 1)
    st, txt = _soap(media, '<GetProfiles xmlns="http://www.onvif.org/ver10/media/wsdl"/>', user, pwd, offset)
    if st != 200:
        return dict(ok=False, error="La cámara rechazó GetProfiles (HTTP %s). Revisa usuario/contraseña "
                                    "y que ONVIF esté activado." % st, info=info, offset=round(offset))
    profiles = []
    for pm in re.finditer(r"<\w*:?Profiles[^>]*token=\"([^\"]+)\"[^>]*>(.*?)</\w*:?Profiles>", txt, re.S):
        tok, body = pm.group(1), pm.group(2)
        name = _tag(body, "Name")
        w, h = _tag(body, "Width"), _tag(body, "Height")
        enc = _tag(body, "Encoding")
        profiles.append(dict(token=tok, name=name, res=("%sx%s" % (w, h)) if w else "", enc=enc))
    streams = []
    for p in profiles[:8]:
        body = ('<GetStreamUri xmlns="http://www.onvif.org/ver10/media/wsdl"><StreamSetup>'
                '<Stream xmlns="http://www.onvif.org/ver10/schema">RTP-Unicast</Stream>'
                '<Transport xmlns="http://www.onvif.org/ver10/schema"><Protocol>RTSP</Protocol></Transport>'
                '</StreamSetup><ProfileToken>%s</ProfileToken></GetStreamUri>' % _xml_esc(p["token"]))
        st, txt = _soap(media, body, user, pwd, offset)
        uri = _tag(txt, "Uri").replace("&amp;", "&")
        if uri:
            pu = urlparse(uri)
            if pu.hostname and pu.hostname != ip:
                uri = uri.replace(pu.hostname, ip, 1)
            p["uri"] = uri
            streams.append(p)
    snapshot = ""
    if profiles:
        st, txt = _soap(media, '<GetSnapshotUri xmlns="http://www.onvif.org/ver10/media/wsdl"><ProfileToken>%s'
                               '</ProfileToken></GetSnapshotUri>' % _xml_esc(profiles[0]["token"]), user, pwd, offset)
        snapshot = _tag(txt, "Uri").replace("&amp;", "&")
        if snapshot:
            ps = urlparse(snapshot)
            if ps.hostname and ps.hostname != ip:
                snapshot = snapshot.replace(ps.hostname, ip, 1)
    return dict(ok=bool(streams), info=info, streams=streams, offset=round(offset), snapshot=snapshot,
                error=None if streams else "No se obtuvieron URLs RTSP")



# ---------------------------------------------------------------- RTSP real (DESCRIBE con auth)


def _rtsp_req(sock, method, url, cseq, auth=None):
    msg = "%s %s RTSP/1.0\r\nCSeq: %d\r\nUser-Agent: CCTV-Tester\r\nAccept: application/sdp\r\n" % (
        method, url, cseq)
    if auth:
        msg += "Authorization: %s\r\n" % auth
    sock.sendall((msg + "\r\n").encode())
    data = b""
    while b"\r\n\r\n" not in data and len(data) < 65536:
        c = sock.recv(4096)
        if not c:
            break
        data += c
    head, _, body = data.partition(b"\r\n\r\n")
    head = head.decode("latin-1", "replace")
    m = re.search(r"(?im)^content-length:\s*(\d+)", head)
    if m:
        need = int(m.group(1))
        while len(body) < need:
            c = sock.recv(4096)
            if not c:
                break
            body += c
    code = int(re.match(r"RTSP/\d\.\d\s+(\d+)", head).group(1)) if re.match(r"RTSP/\d\.\d\s+(\d+)", head) else 0
    return code, head, body.decode("utf-8", "replace")


def rtsp_check(url, user="", pwd="", timeout=4):
    """DESCRIBE real al stream: comprueba credenciales y devuelve codec."""
    pu = urlparse(url)
    host, port = pu.hostname, pu.port or 554
    user = user or unquote(pu.username or "")
    pwd = pwd or unquote(pu.password or "")
    clean = "rtsp://%s:%d%s%s" % (host, port, pu.path or "/", ("?" + pu.query) if pu.query else "")
    out = dict(url=clean, ok=False, code=None, codec=None, server=None, auth=None, error=None)
    try:
        s = socket.create_connection((host, port), timeout=timeout)
        s.settimeout(timeout)
        code, head, body = _rtsp_req(s, "DESCRIBE", clean, 1)
        if code == 401:
            out["auth"] = "requerida"
            hs = re.findall(r"(?im)^www-authenticate:\s*(.+)$", head)
            dig = next((h for h in hs if h.lower().startswith("digest")), None)
            if dig:
                realm = re.search(r'realm="([^"]*)"', dig)
                nonce = re.search(r'nonce="([^"]*)"', dig)
                realm = realm.group(1) if realm else ""
                nonce = nonce.group(1) if nonce else ""
                md5 = lambda x: hashlib.md5(x.encode()).hexdigest()
                resp = md5("%s:%s:%s" % (md5("%s:%s:%s" % (user, realm, pwd)), nonce, md5("DESCRIBE:" + clean)))
                auth = 'Digest username="%s", realm="%s", nonce="%s", uri="%s", response="%s"' % (
                    user, realm, nonce, clean, resp)
            else:
                auth = "Basic " + base64.b64encode(("%s:%s" % (user, pwd)).encode()).decode()
            code, head, body = _rtsp_req(s, "DESCRIBE", clean, 2, auth)
        s.close()
        out["code"] = code
        sv = re.search(r"(?im)^server:\s*(.+)$", head)
        out["server"] = sv.group(1).strip() if sv else None
        if code == 200:
            out["ok"] = True
            v = re.search(r"m=video.*?(?:a=rtpmap:\d+\s+([\w-]+)/)", body, re.S)
            out["codec"] = v.group(1).upper() if v else None
            a = re.search(r"m=audio.*?(?:a=rtpmap:\d+\s+([\w-]+)/)", body, re.S)
            out["audio"] = a.group(1).upper() if a else None
            if out["auth"] is None:
                out["auth"] = "sin contraseña (inseguro)"
            else:
                out["auth"] = "correcta"
        elif code == 401:
            out["error"] = "Usuario o contraseña incorrectos"
            out["auth"] = "incorrecta"
        elif code == 404:
            out["error"] = "Ruta de stream no existe (404)"
        else:
            out["error"] = "Respuesta RTSP %s" % code
    except Exception as e:
        out["error"] = "Sin conexión RTSP: %s" % e
    return out


RTSP_TEMPLATES = {
    "Hikvision": ["/Streaming/Channels/101", "/Streaming/Channels/102"],
    "Dahua": ["/cam/realmonitor?channel=1&subtype=0", "/cam/realmonitor?channel=1&subtype=1"],
    "Imou": ["/cam/realmonitor?channel=1&subtype=0"],
    "Ezviz": ["/Streaming/Channels/101"],
    "Uniview": ["/media/video1", "/media/video2"],
    "Axis": ["/axis-media/media.amp"],
    "Hanwha (Samsung)": ["/profile2/media.smp"],
    "Reolink": ["/h264Preview_01_main"],
    "Xiongmai (XMeye)": ["/user=admin&password=&channel=1&stream=0.sdp"],
}



# ---------------------------------------------------------------- RTSP: sesión real (bitrate)


class _Rtsp:
    """Cliente RTSP mínimo sobre TCP (interleaved) con autenticación Basic/Digest."""

    def __init__(self, url, user="", pwd="", timeout=5):
        pu = urlparse(url)
        self.host, self.port = pu.hostname, pu.port or 554
        self.user = user or unquote(pu.username or "")
        self.pwd = pwd or unquote(pu.password or "")
        self.url = "rtsp://%s:%d%s%s" % (self.host, self.port, pu.path or "/", ("?" + pu.query) if pu.query else "")
        self.s = socket.create_connection((self.host, self.port), timeout=timeout)
        self.s.settimeout(timeout)
        self.buf = b""
        self.cseq = 0
        self.auth = None
        self.session = None

    def _fill(self):
        c = self.s.recv(65536)
        if not c:
            raise ConnectionError("La cámara cerró la conexión")
        self.buf += c

    def _auth_header(self, method, uri):
        if not self.auth:
            return None
        kind, realm, nonce = self.auth
        if kind == "basic":
            return "Basic " + base64.b64encode(("%s:%s" % (self.user, self.pwd)).encode()).decode()
        md5 = lambda x: hashlib.md5(x.encode()).hexdigest()
        resp = md5("%s:%s:%s" % (md5("%s:%s:%s" % (self.user, realm, self.pwd)), nonce, md5(method + ":" + uri)))
        return 'Digest username="%s", realm="%s", nonce="%s", uri="%s", response="%s"' % (
            self.user, realm, nonce, uri, resp)

    def _read_response(self):
        while True:
            # descarta tramas binarias que lleguen antes de la respuesta
            while self.buf[:1] == b"$":
                if len(self.buf) < 4:
                    self._fill()
                    continue
                n = struct.unpack("!H", self.buf[2:4])[0]
                while len(self.buf) < 4 + n:
                    self._fill()
                self.buf = self.buf[4 + n:]
            i = self.buf.find(b"\r\n\r\n")
            if i >= 0 and not self.buf.startswith(b"$"):
                break
            self._fill()
        head = self.buf[:i].decode("latin-1", "replace")
        self.buf = self.buf[i + 4:]
        m = re.search(r"(?im)^content-length:\s*(\d+)", head)
        body = b""
        if m:
            n = int(m.group(1))
            while len(self.buf) < n:
                self._fill()
            body, self.buf = self.buf[:n], self.buf[n:]
        code = re.match(r"RTSP/\d\.\d\s+(\d+)", head)
        return (int(code.group(1)) if code else 0), head, body.decode("utf-8", "replace")

    def request(self, method, uri, extra=""):
        for attempt in (0, 1):
            self.cseq += 1
            msg = "%s %s RTSP/1.0\r\nCSeq: %d\r\nUser-Agent: PulsePing\r\n%s" % (method, uri, self.cseq, extra)
            if self.session:
                msg += "Session: %s\r\n" % self.session
            a = self._auth_header(method, uri)
            if a:
                msg += "Authorization: %s\r\n" % a
            self.s.sendall((msg + "\r\n").encode())
            code, head, body = self._read_response()
            if code == 401 and attempt == 0 and not self.auth:
                hs = re.findall(r"(?im)^www-authenticate:\s*(.+)$", head)
                dig = next((h for h in hs if h.lower().startswith("digest")), None)
                if dig:
                    r = re.search(r'realm="([^"]*)"', dig)
                    n = re.search(r'nonce="([^"]*)"', dig)
                    self.auth = ("digest", r.group(1) if r else "", n.group(1) if n else "")
                else:
                    self.auth = ("basic", "", "")
                continue
            return code, head, body
        return code, head, body

    def close(self):
        try:
            if self.session:
                self.s.sendall(("TEARDOWN %s RTSP/1.0\r\nCSeq: %d\r\nSession: %s\r\n\r\n"
                                % (self.url, self.cseq + 1, self.session)).encode())
        except Exception:
            pass
        try:
            self.s.close()
        except Exception:
            pass


def rtsp_stream_test(url, user, pwd, seconds, counter, stop_ev):
    """Recibe el vídeo real de la cámara. Devuelve códec, fps, paquetes perdidos..."""
    r = _Rtsp(url, user, pwd)
    try:
        code, head, sdp = r.request("DESCRIBE", r.url, "Accept: application/sdp\r\n")
        if code == 401:
            raise ValueError("Usuario o contraseña incorrectos")
        if code != 200:
            raise ValueError("La cámara respondió %s al pedir el vídeo" % code)
        base = re.search(r"(?im)^content-base:\s*(\S+)", head)
        base = base.group(1) if base else r.url
        mv = sdp.find("m=video")
        vpart = sdp[mv:] if mv >= 0 else sdp
        nxt = vpart.find("\nm=", 2)
        if nxt > 0:
            vpart = vpart[:nxt]
        ctrl = re.search(r"a=control:(\S+)", vpart)
        ctrl = ctrl.group(1) if ctrl else ""
        if ctrl.startswith("rtsp://"):
            track = ctrl
        elif ctrl in ("", "*"):
            track = base
        else:
            track = base.rstrip("/") + "/" + ctrl
        codec = re.search(r"a=rtpmap:\d+\s+([\w-]+)/", vpart)
        codec = codec.group(1).upper() if codec else "?"
        code, head, _ = r.request("SETUP", track, "Transport: RTP/AVP/TCP;unicast;interleaved=0-1\r\n")
        if code != 200:
            raise ValueError("SETUP rechazado (%s)" % code)
        ses = re.search(r"(?im)^session:\s*([^;\r\n]+)", head)
        r.session = ses.group(1).strip() if ses else None
        code, head, _ = r.request("PLAY", base, "Range: npt=0.000-\r\n")
        if code != 200:
            raise ValueError("PLAY rechazado (%s)" % code)
        frames, pkts, lost, last_seq = 0, 0, 0, None
        t_end = time.monotonic() + seconds
        r.s.settimeout(3)
        while time.monotonic() < t_end and not stop_ev.is_set():
            while len(r.buf) < 4:
                r._fill()
            if r.buf[:1] != b"$":
                i = r.buf.find(b"$")
                if i < 0:
                    r.buf = b""
                    continue
                r.buf = r.buf[i:]
                continue
            ch = r.buf[1]
            n = struct.unpack("!H", r.buf[2:4])[0]
            while len(r.buf) < 4 + n:
                r._fill()
            pkt, r.buf = r.buf[4:4 + n], r.buf[4 + n:]
            counter[0] += n + 4
            if ch == 0 and len(pkt) >= 12:
                pkts += 1
                seq = struct.unpack("!H", pkt[2:4])[0]
                if last_seq is not None:
                    gap = (seq - last_seq - 1) & 0xFFFF
                    if 0 < gap < 1000:
                        lost += gap
                last_seq = seq
                if pkt[1] & 0x80:
                    frames += 1
        return dict(codec=codec, frames=frames, rtp_packets=pkts, rtp_lost=lost)
    finally:
        r.close()


# ---------------------------------------------------------------- test de velocidad

_BLOB = os.urandom(65536)
CF_DOWN = "https://speed.cloudflare.com/__down?bytes=50000000"
CF_UP = ("speed.cloudflare.com", "/__up")


class SpeedTest:
    def __init__(self):
        self.lock = threading.Lock()
        self.running = False
        self.samples = []
        self.result = {}
        self.error = None
        self.phase = ""
        self.cfg = {}
        self.stop_ev = threading.Event()
        self.thread = None
        self.t0 = None

    def start(self, kind, host="", port=0, seconds=8, url="", user="", pwd=""):
        self.stop()
        self.cfg = dict(kind=kind, host=(host or "").strip(), port=int(port or 0),
                        seconds=min(60, max(3, float(seconds))), url=url.strip(), user=user)
        self._pwd = pwd
        if kind in ("lan", "iperf") and not self.cfg["host"]:
            raise ValueError("Indica la IP del equipo de destino")
        if kind == "camera" and not (self.cfg["url"] or self.cfg["host"]):
            raise ValueError("Indica la IP o la URL RTSP de la cámara")
        if kind == "iperf" and not shutil.which("iperf3"):
            raise ValueError("Falta iperf3. En Termux: pkg install iperf3")
        with self.lock:
            self.samples, self.result, self.error, self.phase = [], {}, None, ""
        self.stop_ev = threading.Event()
        self.running = True
        self.t0 = time.time()
        self.thread = threading.Thread(target=self._run, daemon=True)
        self.thread.start()

    def stop(self):
        self.stop_ev.set()
        if self.thread and self.thread.is_alive() and threading.current_thread() is not self.thread:
            self.thread.join(timeout=10)
        self.running = False

    # mide bytes de un contador compartido cada 0,5 s
    def _measure(self, phase, workers, seconds):
        counter = [0]
        stop = threading.Event()
        errs = []

        def wrap(fn):
            def w():
                try:
                    fn(counter, stop)
                except Exception as e:
                    errs.append(str(e))
            return w
        ths = [threading.Thread(target=wrap(f), daemon=True) for f in workers]
        self.phase = phase
        t_start = time.monotonic()
        for t in ths:
            t.start()
        last, last_t = 0, t_start
        vals = []
        while time.monotonic() - t_start < seconds and not self.stop_ev.is_set():
            time.sleep(0.5)
            now = time.monotonic()
            c = counter[0]
            mbps = (c - last) * 8 / (now - last_t) / 1e6
            last, last_t = c, now
            vals.append(mbps)
            with self.lock:
                self.samples.append((round(time.time() - self.t0, 1), round(mbps, 2), phase))
            if not any(t.is_alive() for t in ths):
                break
        stop.set()
        elapsed = max(0.1, time.monotonic() - t_start)
        if counter[0] == 0 and errs:
            raise ValueError(errs[0])
        # descartamos el primer segundo (arranque TCP)
        steady = vals[2:] if len(vals) > 4 else vals
        return dict(mbps=round(counter[0] * 8 / elapsed / 1e6, 2),
                    peak=round(max(vals), 2) if vals else 0,
                    steady=round(sum(steady) / len(steady), 2) if steady else 0,
                    bytes=counter[0], secs=round(elapsed, 1))

    def _run(self):
        k = self.cfg["kind"]
        try:
            eth = eth_iface()
            link = (eth or {}).get("speed")
            res = dict(kind=k, link=link)
            if k == "lan":
                host, port, sec = self.cfg["host"], self.cfg["port"] or 8080, self.cfg["seconds"]
                lat = ping_many([host], 1.0).get(host)
                res["latency"] = lat
                res["down"] = self._measure("bajada", [self._http_down("http://%s:%d/speed/down?bytes=2000000000"
                                                                       % (host, port))] * 4, sec)
                if not self.stop_ev.is_set():
                    res["up"] = self._measure("subida", [self._http_up(host, port, "/speed/up", False)] * 4, sec)
            elif k == "internet":
                t1 = time.monotonic()
                try:
                    socket.create_connection(("speed.cloudflare.com", 443), timeout=4).close()
                    res["latency"] = round((time.monotonic() - t1) * 1000, 1)
                except OSError:
                    raise ValueError("Sin acceso a internet por esta red (normal en redes de cámaras aisladas)")
                sec = self.cfg["seconds"]
                res["down"] = self._measure("bajada", [self._http_down(CF_DOWN)] * 4, sec)
                if not self.stop_ev.is_set():
                    res["up"] = self._measure("subida", [self._http_up(CF_UP[0], 443, CF_UP[1], True)] * 3, sec)
            elif k == "iperf":
                res["latency"] = ping_many([self.cfg["host"]], 1.0).get(self.cfg["host"])
                for phase, rev in (("bajada", True), ("subida", False)):
                    if self.stop_ev.is_set():
                        break
                    res["down" if rev else "up"] = self._iperf(phase, rev)
            elif k == "camera":
                url = self.cfg["url"] or self._camera_url(self.cfg["host"])
                res["url"] = url
                info = {}

                def worker(counter, stop):
                    info.update(rtsp_stream_test(url, self.cfg["user"], self._pwd, self.cfg["seconds"] + 1,
                                                 counter, stop))
                m = self._measure("vídeo", [worker], self.cfg["seconds"])
                time.sleep(0.3)
                res["stream"] = m
                res.update(info)
                if info.get("frames"):
                    res["fps"] = round(info["frames"] / max(0.1, m["secs"]), 1)
            res["verdict"] = self._verdict(res)
            with self.lock:
                self.result = res
        except Exception as e:
            self.error = str(e)
        finally:
            self.phase = ""
            self.running = False

    def _camera_url(self, host):
        d = DISCOVERED.get(host, {})
        vend = d.get("vendor") or vendor_of(d.get("mac")) or vendor_of(neighbors().get(host)) or "Hikvision"
        path = RTSP_TEMPLATES.get(vend, RTSP_TEMPLATES["Hikvision"])[0]
        return "rtsp://%s:554%s" % (host, path)

    def _http_down(self, url):
        def fn(counter, stop):
            opener = urllib.request.build_opener(urllib.request.ProxyHandler({}))
            while not stop.is_set():
                with opener.open(urllib.request.Request(url, headers={"User-Agent": "PulsePing"}), timeout=8) as r:
                    while not stop.is_set():
                        c = r.read(65536)
                        if not c:
                            break
                        counter[0] += len(c)
        return fn

    def _http_up(self, host, port, path, tls):
        import http.client

        def fn(counter, stop):
            while not stop.is_set():
                C = http.client.HTTPSConnection if tls else http.client.HTTPConnection
                c = C(host, port, timeout=8)
                total = 25_000_000
                c.putrequest("POST", path)
                c.putheader("Content-Type", "application/octet-stream")
                c.putheader("Content-Length", str(total))
                c.endheaders()
                sent = 0
                try:
                    while sent < total and not stop.is_set():
                        n = min(len(_BLOB), total - sent)
                        c.send(_BLOB[:n])
                        sent += n
                        counter[0] += n
                    if sent >= total:
                        c.getresponse().read()
                finally:
                    c.close()
        return fn

    def _iperf(self, phase, reverse):
        cmd = ["iperf3", "-c", self.cfg["host"], "-t", str(int(self.cfg["seconds"])), "-i", "0.5", "-f", "m",
               "-P", "4", "--forceflush"]
        if self.cfg["port"]:
            cmd += ["-p", str(self.cfg["port"])]
        if reverse:
            cmd.append("-R")
        self.phase = phase
        p = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        final, vals, err = None, [], []
        for line in p.stdout:
            if self.stop_ev.is_set():
                p.kill()
                break
            m = re.search(r"\[(SUM|\s*\d+)\]\s+[\d.]+-[\d.]+\s+sec\s+[\d.]+\s+\w+\s+([\d.]+)\s+Mbits/sec(.*)", line)
            if m:
                is_sum = m.group(1) == "SUM"
                tail = m.group(3)
                v = float(m.group(2))
                if "sender" in tail or "receiver" in tail:
                    if is_sum and "receiver" in tail:
                        final = v
                    continue
                if is_sum:
                    vals.append(v)
                    with self.lock:
                        self.samples.append((round(time.time() - self.t0, 1), v, phase))
            elif "error" in line.lower() or "unable" in line.lower():
                err.append(line.strip())
        p.wait()
        if final is None and err:
            raise ValueError("iperf3: " + err[0])
        steady = vals[2:] if len(vals) > 4 else vals
        return dict(mbps=final if final is not None else (round(sum(vals) / len(vals), 2) if vals else 0),
                    peak=max(vals) if vals else 0,
                    steady=round(sum(steady) / len(steady), 2) if steady else 0)

    @staticmethod
    def _verdict(res):
        k, link = res["kind"], res.get("link")
        if k == "camera":
            s, fps, lost = res["stream"]["mbps"], res.get("fps"), res.get("rtp_lost", 0)
            if not res["stream"]["bytes"]:
                return ("fail", "No llega vídeo de la cámara.")
            msg = "La cámara envía %.1f Mbps%s." % (s, (" a %.0f imágenes/s" % fps) if fps else "")
            if lost:
                return ("warn", msg + " Se han perdido %d paquetes de vídeo: red saturada o cable con errores." % lost)
            if link and s > link * 0.7:
                return ("warn", msg + " Ocupa más del 70%% del enlace de %d Mbps." % link)
            return ("ok", msg + " Llega completo, sin pérdidas.")
        d = (res.get("down") or {}).get("steady") or (res.get("down") or {}).get("mbps") or 0
        u = (res.get("up") or {}).get("steady") or (res.get("up") or {}).get("mbps") or 0
        if k == "internet":
            if u < 2:
                return ("warn", "Subida de %.1f Mbps: justa para ver las cámaras desde fuera (1 cámara en "
                                "subflujo necesita ~0,5–1 Mbps, en principal 2–6 Mbps)." % u)
            return ("ok", "Subida de %.1f Mbps: unas %d cámaras en subflujo a la vez desde fuera." % (u, int(u / 0.8)))
        if not link:
            return ("ok", "Bajada %.0f Mbps · subida %.0f Mbps." % (d, u))
        worst = min(d, u) if u else d
        ratio = worst / link
        if ratio >= 0.8:
            return ("ok", "%.0f Mbps sobre un enlace de %d Mbps: la red rinde al %d%%." % (worst, link, ratio * 100))
        if ratio >= 0.5:
            return ("warn", "%.0f Mbps sobre %d Mbps (%d%%). Puede haber un switch saturado, un tramo a menor "
                            "velocidad o un equipo lento." % (worst, link, ratio * 100))
        return ("fail", "Solo %.0f Mbps sobre %d Mbps (%d%%). Revisa cable, switch o el equipo de destino."
                % (worst, link, ratio * 100))

    def snapshot(self, since=0.0):
        with self.lock:
            return dict(running=self.running, phase=self.phase, cfg=self.cfg, error=self.error,
                        result=self.result, samples=[s for s in self.samples if s[0] > since],
                        elapsed=round(time.time() - self.t0, 1) if self.t0 else 0,
                        tools=dict(iperf3=bool(shutil.which("iperf3")), ffmpeg=bool(shutil.which("ffmpeg"))))


SPEED = SpeedTest()


# ---------------------------------------------------------------- visor de vídeo

VIEW = {}
_VIEW_SEQ = [0]


def _http_get_auth(url, user, pwd, timeout=5):
    pm = urllib.request.HTTPPasswordMgrWithDefaultRealm()
    pm.add_password(None, url, user, pwd)
    opener = urllib.request.build_opener(urllib.request.ProxyHandler({}),
                                         urllib.request.HTTPDigestAuthHandler(pm),
                                         urllib.request.HTTPBasicAuthHandler(pm))
    with opener.open(urllib.request.Request(url, headers={"User-Agent": "PulsePing"}), timeout=timeout) as r:
        return r.headers.get("Content-Type", ""), r.read(8_000_000)


SNAP_TEMPLATES = {
    "Hikvision": ["/ISAPI/Streaming/channels/101/picture", "/ISAPI/Streaming/channels/1/picture"],
    "Ezviz": ["/ISAPI/Streaming/channels/101/picture"],
    "Dahua": ["/cgi-bin/snapshot.cgi?channel=1"], "Imou": ["/cgi-bin/snapshot.cgi?channel=1"],
    "Axis": ["/axis-cgi/jpg/image.cgi"], "Uniview": ["/images/snapshot.jpg"],
    "Reolink": ["/cgi-bin/api.cgi?cmd=Snap&channel=0&rs=pulseping"],
}


def viewer_add(ip, user, pwd, url="", name=""):
    ip = ip.strip()
    cam = dict(ip=ip, user=user, name=name or ip, main="", sub="", snap="", vendor="", note="")
    d = DISCOVERED.get(ip, {})
    cam["vendor"] = d.get("vendor") or vendor_of(d.get("mac")) or vendor_of(neighbors().get(ip)) or ""
    if url:
        cam["main"] = url
    else:
        try:
            o = onvif_streams(ip, user, pwd, d.get("onvif_url"))
        except Exception:
            o = {}
        st = o.get("streams") or []
        if st:
            cam["main"] = st[0]["uri"]
            cam["sub"] = st[1]["uri"] if len(st) > 1 else ""
            cam["res"] = st[0].get("res", "")
        if o.get("snapshot"):
            cam["snap"] = o["snapshot"]
        if o.get("info", {}).get("manufacturer") and not cam["vendor"]:
            cam["vendor"] = o["info"]["manufacturer"]
        if not st:
            vend = cam["vendor"] if cam["vendor"] in RTSP_TEMPLATES else "Hikvision"
            paths = RTSP_TEMPLATES[vend]
            cam["main"] = "rtsp://%s:554%s" % (ip, paths[0])
            cam["sub"] = "rtsp://%s:554%s" % (ip, paths[1]) if len(paths) > 1 else ""
            cam["note"] = (o.get("error") or "ONVIF no disponible") + ": se usa la URL típica de %s" % vend
    if not cam["snap"]:
        for p in SNAP_TEMPLATES.get(cam["vendor"], []):
            cam["snap"] = "http://%s%s" % (ip, p)
            break
    _VIEW_SEQ[0] += 1
    cid = str(_VIEW_SEQ[0])
    cam["id"] = cid
    VIEW[cid] = dict(cam, pwd=pwd)
    return cam


NVR_TPL = [
    ("Hikvision", "/Streaming/Channels/{c}01", "/Streaming/Channels/{c}02", "/ISAPI/Streaming/channels/{c}01/picture"),
    ("Dahua", "/cam/realmonitor?channel={c}&subtype=0", "/cam/realmonitor?channel={c}&subtype=1",
     "/cgi-bin/snapshot.cgi?channel={c}"),
    ("Uniview", "/unicast/c{c}/s0/live", "/unicast/c{c}/s1/live", ""),
]


def viewer_nvr(ip, user, pwd, maxch=32):
    """Detecta los canales con imagen de un grabador (NVR/DVR) y los añade al visor."""
    ip = ip.strip()
    maxch = max(1, min(64, int(maxch or 32)))
    d = DISCOVERED.get(ip, {})
    vend = d.get("vendor") or vendor_of(d.get("mac")) or vendor_of(neighbors().get(ip)) or ""
    order = sorted(NVR_TPL, key=lambda t: t[0] != vend and not (vend in ("Imou",) and t[0] == "Dahua"))
    tpl, last = None, None
    for t in order:
        r = rtsp_check("rtsp://%s:554%s" % (ip, t[2].format(c=1)), user, pwd)
        last = r
        if r["code"] == 401:
            raise ValueError("Usuario o contraseña incorrectos en el grabador")
        if r["ok"]:
            tpl = t
            break
        if r["error"] and r["error"].startswith("Sin conexión"):
            raise ValueError("El grabador %s no responde en RTSP (puerto 554)" % ip)
    if not tpl:
        raise ValueError("No reconozco las rutas de vídeo de este grabador (%s)" % ((last or {}).get("error") or "?"))
    name, pmain, psub, psnap = tpl

    def probe(c):
        if c == 1:
            return c, True
        return c, rtsp_check("rtsp://%s:554%s" % (ip, psub.format(c=c)), user, pwd, timeout=3)["ok"]
    with ThreadPoolExecutor(max_workers=8) as ex:
        found = sorted(c for c, ok in ex.map(probe, range(1, maxch + 1)) if ok)
    for k in [k for k, v in VIEW.items() if v["ip"] == ip]:
        VIEW.pop(k)
    cams = []
    for c in found:
        _VIEW_SEQ[0] += 1
        cid = str(_VIEW_SEQ[0])
        cam = dict(id=cid, ip=ip, user=user, name="CH%d" % c, vendor=name, channel=c, group=ip, note="",
                   main="rtsp://%s:554%s" % (ip, pmain.format(c=c)), sub="rtsp://%s:554%s" % (ip, psub.format(c=c)),
                   snap=("http://%s%s" % (ip, psnap.format(c=c))) if psnap else "")
        VIEW[cid] = dict(cam, pwd=pwd)
        cams.append(cam)
    return dict(ip=ip, vendor=name, channels=found, cams=cams)


def viewer_public():
    return [{k: v for k, v in c.items() if k != "pwd"} for c in VIEW.values()]


def viewer_snapshot(cid):
    c = VIEW.get(cid)
    if not c:
        raise ValueError("Cámara no encontrada")
    if c.get("snap"):
        try:
            ct, data = _http_get_auth(c["snap"], c["user"], c["pwd"])
            if data[:2] == b"\xff\xd8":
                return data
        except Exception:
            pass
    if shutil.which("ffmpeg"):
        url = _with_creds(c["sub"] or c["main"], c["user"], c["pwd"])
        p = subprocess.run(["ffmpeg", "-nostdin", "-loglevel", "error"] + _ff_input(url) + [
                            "-frames:v", "1", "-vf", "scale=960:-2", "-q:v", "5", "-f", "image2", "pipe:1"],
                           capture_output=True, timeout=12)
        if p.stdout[:2] == b"\xff\xd8":
            return p.stdout
        raise ValueError("ffmpeg: " + p.stderr.decode("utf-8", "replace")[-200:])
    raise ValueError("Sin imagen: la cámara no da instantáneas. Instala ffmpeg (pkg install ffmpeg)")


def _ff_input(url):
    """Opciones de entrada de ffmpeg: RTSP por TCP (más fiable en redes de CCTV)."""
    pre = ["-rtsp_transport", "tcp"] if url.lower().startswith("rtsp") else []
    return pre + ["-fflags", "nobuffer", "-flags", "low_delay", "-i", url]


def _with_creds(url, user, pwd):
    if not user or "@" in url.split("//", 1)[-1].split("/", 1)[0]:
        return url
    from urllib.parse import quote
    return re.sub(r"^rtsp://", "rtsp://%s:%s@" % (quote(user, safe=""), quote(pwd or "", safe="")), url, 1)


# ---------------------------------------------------------------- puesta en marcha


def _chk(cid, name, status, detail="", fix=""):
    return dict(id=cid, name=name, status=status, detail=detail, fix=fix)


def link_checks(eth):
    out = []
    if not eth:
        out.append(_chk("link", "Adaptador Ethernet", "fail", "No se detecta adaptador USB‑C a RJ45",
                        "Conecta el adaptador (chip RTL8153/AX88179) y comprueba que el móvil tenga OTG."))
        return out
    if eth.get("carrier") is False:
        out.append(_chk("link", "Enlace físico", "fail", "Sin enlace en %s" % eth["name"],
                        "Cable cortado o mal crimpado, puerto del switch apagado, o equipo sin alimentación/PoE. "
                        "Prueba otro latiguillo y otro puerto del switch."))
        return out
    sp = eth.get("speed")
    if sp == 1000:
        out.append(_chk("link", "Enlace físico", "ok", "1000 Mbps %s" % (eth.get("duplex") or ""),
                        "Gigabit: los 4 pares funcionan."))
    elif sp == 100:
        out.append(_chk("link", "Enlace físico", "ok", "100 Mbps %s" % (eth.get("duplex") or ""),
                        "Normal en cámaras IP. Si el otro extremo es un switch/NVR gigabit y esperabas 1000, "
                        "falla un par azul (4‑5) o marrón (7‑8)."))
    elif sp == 10:
        out.append(_chk("link", "Enlace físico", "warn", "10 Mbps",
                        "Velocidad muy baja: cable dañado, demasiado largo (>100 m) o mala conexión."))
    else:
        out.append(_chk("link", "Enlace físico", "ok" if eth.get("carrier") else "warn",
                        "Enlace activo" if eth.get("carrier") else "Estado desconocido",
                        "Android no deja leer la velocidad en este móvil."))
    if eth.get("duplex") == "half":
        out.append(_chk("duplex", "Dúplex", "warn", "Half‑duplex",
                        "Negociación incorrecta: revisa el cable o fija velocidad/dúplex en el switch."))
    return out


def _subnet_of(eth):
    if eth and eth.get("ip") and eth.get("prefix"):
        return ipaddress.IPv4Network("%s/%d" % (eth["ip"], eth["prefix"]), strict=False)
    return None


def commission(ip, user="", pwd="", stream_url="", ping_count=30):
    t0 = time.time()
    eth = eth_iface()
    c0 = PingMonitor._counters(eth)
    checks = link_checks(eth)
    d = DISCOVERED.get(ip, {})
    net = _subnet_of(eth)
    try:
        ipaddress.IPv4Address(ip)
    except ValueError:
        ip = socket.gethostbyname(ip)
    if net and ipaddress.IPv4Address(ip) not in net:
        checks.append(_chk("subnet", "Subred", "warn", "La cámara (%s) no está en la red del móvil (%s)" % (ip, net),
                           "Cambia la IP de la cámara a la red de la instalación, o pon el móvil en su red."))
    if d.get("dup_ip"):
        checks.append(_chk("dup", "IP duplicada", "fail", "Hay más de un equipo con la IP %s" % ip,
                           "Asigna una IP única a cada cámara. Revisa la tabla de equipos encontrados."))
    if FACTORY_IPS.get(ip):
        checks.append(_chk("factory", "IP de fábrica", "warn", "%s es la IP por defecto de %s" % (ip, FACTORY_IPS[ip]),
                           "Cambia la IP antes de conectar otra cámara igual, o habrá conflicto."))
    if d.get("activated") is False:
        checks.append(_chk("activ", "Activación", "fail", "Cámara NO activada",
                           "Actívala desde el navegador (http://%s) poniendo una contraseña segura." % ip))
    elif d.get("activated") is True:
        checks.append(_chk("activ", "Activación", "ok", "Activada"))

    # Ping con carga (1000 bytes, 10 por segundo)
    rtts = []
    for _ in range(int(ping_count)):
        t1 = time.monotonic()
        rtts.append(ping_many([ip], 1.0, 1000).get(ip))
        time.sleep(max(0, 0.1 - (time.monotonic() - t1)))
    ok = [r for r in rtts if r is not None]
    loss = 100.0 * (len(rtts) - len(ok)) / len(rtts)
    if not ok:
        checks.append(_chk("ping", "Ping (%d × 1000 B)" % len(rtts), "fail", "Sin respuesta",
                           "Comprueba IP/subred, que la cámara esté encendida (PoE) y que no tenga el ping bloqueado."))
    else:
        avg, mx = sum(ok) / len(ok), max(ok)
        st = "ok" if loss == 0 and avg < 10 else ("warn" if loss <= 2 else "fail")
        checks.append(_chk("ping", "Ping (%d × 1000 B)" % len(rtts), st,
                           "Pérdida %.0f%% · media %.1f ms · máx %.1f ms" % (loss, avg, mx),
                           "" if st == "ok" else "Pérdidas o latencia alta: cable dañado, empalme, conector mal "
                                                 "crimpado, PoE insuficiente o switch saturado."))
    alive = bool(ok)
    ports = scan_ports(ip, sorted(set(QUICK_PORTS + [8080, 8443])), 0.8, banners=False) if alive else []
    op = [p["port"] for p in ports]
    if alive:
        web = [p for p in op if p in HTTP_PORTS]
        checks.append(_chk("web", "Acceso web", "ok" if web else "warn",
                           ("Puertos " + ", ".join(map(str, web)) + " · " + http_banner(ip, web[0])) if web
                           else "Sin servidor web",
                           "" if web else "Puede tener el puerto web cambiado: haz un escaneo completo de puertos."))
        checks.append(_chk("rtspport", "Puerto RTSP 554", "ok" if 554 in op else "warn",
                           "Abierto" if 554 in op else "Cerrado",
                           "" if 554 in op else "RTSP desactivado o en otro puerto."))
        sdk = [p for p in op if p in (8000, 37777, 34567)]
        if sdk:
            checks.append(_chk("sdk", "Puerto de grabador/app", "ok",
                               ", ".join("%d %s" % (p, PORTS.get(p, "")) for p in sdk)))
    # ONVIF
    onv = None
    if alive:
        url = d.get("onvif_url") or "http://%s/onvif/device_service" % ip
        try:
            st, txt = _soap(url, '<GetSystemDateAndTime xmlns="http://www.onvif.org/ver10/device/wsdl"/>', timeout=3)
            if st == 200 or "SystemDateAndTime" in txt:
                utc = re.search(r"<\w*:?UTCDateTime>(.*?)</\w*:?UTCDateTime>", txt, re.S)
                skew = None
                if utc:
                    g = lambda n: int(_tag(utc.group(1), n) or 0)
                    cam = datetime.datetime(g("Year"), g("Month"), g("Day"), g("Hour"), g("Minute"), g("Second"))
                    skew = (cam - datetime.datetime.utcnow()).total_seconds()
                checks.append(_chk("onvif", "ONVIF", "ok", "Responde"))
                if skew is not None:
                    st2 = "ok" if abs(skew) < 60 else "warn"
                    checks.append(_chk("time", "Hora de la cámara", st2,
                                       "Desfase %+d s respecto al móvil" % skew,
                                       "" if st2 == "ok" else "Configura NTP o sincroniza la hora: las grabaciones "
                                                              "tendrán fecha incorrecta y ONVIF puede fallar."))
            else:
                checks.append(_chk("onvif", "ONVIF", "warn", "No responde (HTTP %s)" % st,
                                   "Activa ONVIF en la cámara si el grabador es de otra marca."))
        except Exception as e:
            checks.append(_chk("onvif", "ONVIF", "warn", "No responde",
                               "Activa ONVIF en la cámara si el grabador es de otra marca."))
        if user:
            try:
                onv = onvif_streams(ip, user, pwd, d.get("onvif_url"))
            except Exception as e:
                onv = dict(ok=False, error=str(e))
            if onv.get("ok"):
                inf = onv.get("info") or {}
                checks.append(_chk("onvifauth", "Usuario ONVIF", "ok",
                                   " ".join(x for x in (inf.get("manufacturer"), inf.get("model"),
                                                        inf.get("firmwareversion")) if x) or "Correcto"))
            elif onv:
                checks.append(_chk("onvifauth", "Usuario ONVIF", "warn", onv.get("error") or "Fallo",
                                   "En Hikvision crea un usuario ONVIF aparte (Red → Avanzado → Protocolo de integración)."))
    # Stream de vídeo real
    streams = []
    if alive and 554 in op:
        cands = []
        if stream_url:
            cands.append(stream_url)
        if onv and onv.get("streams"):
            cands += [x["uri"] for x in onv["streams"][:1]]
        vend = d.get("vendor") or _guess_vendor(d) or vendor_of(d.get("mac")) or vendor_of(neighbors().get(ip))
        for path in RTSP_TEMPLATES.get(vend, [])[:1]:
            cands.append("rtsp://%s:554%s" % (ip, path))
        if not cands:
            for v in ("Hikvision", "Dahua", "Uniview"):
                cands.append("rtsp://%s:554%s" % (ip, RTSP_TEMPLATES[v][0]))
        seen = set()
        for u in cands:
            if u in seen:
                continue
            seen.add(u)
            r = rtsp_check(u, user, pwd)
            streams.append(r)
            if r["ok"] or r.get("code") == 401:
                break
        best = next((r for r in streams if r["ok"]), streams[-1] if streams else None)
        if best and best["ok"]:
            st = "warn" if best["auth"] and best["auth"].startswith("sin") else "ok"
            checks.append(_chk("stream", "Vídeo RTSP", st,
                               "%s%s · %s" % (best.get("codec") or "vídeo", (" + " + best["audio"]) if best.get("audio") else "",
                                              best["url"]),
                               "El stream no pide contraseña: actívala." if st == "warn" else ""))
        elif best:
            checks.append(_chk("stream", "Vídeo RTSP", "fail" if best.get("code") == 401 else "warn",
                               best.get("error") or "No verificado",
                               "Revisa usuario/contraseña." if best.get("code") == 401 else
                               "Prueba la URL que da ONVIF o la de la marca."))
    c1 = PingMonitor._counters(eth_iface())
    if c0 and c1 and c0.get("rx_crc_errors") is not None and c1.get("rx_crc_errors") is not None:
        dcrc = c1["rx_crc_errors"] - c0["rx_crc_errors"]
        checks.append(_chk("crc", "Errores CRC en el cable", "ok" if dcrc == 0 else "fail",
                           "%d durante la prueba" % dcrc,
                           "" if dcrc == 0 else "Errores de trama: cable o conector dañado, interferencias (cable "
                                                "junto a líneas eléctricas) o empalmes."))
    if c0 and c1 and c0.get("carrier_changes") is not None and c1.get("carrier_changes") is not None:
        dc = c1["carrier_changes"] - c0["carrier_changes"]
        if dc:
            checks.append(_chk("flap", "Caídas de enlace", "fail", "%d caídas durante la prueba" % dc,
                               "Conector flojo, cable dañado o PoE que se reinicia."))
    order = {"fail": 0, "warn": 1, "ok": 2}
    worst = min((c["status"] for c in checks), key=lambda x: order.get(x, 3)) if checks else "ok"
    return dict(ip=ip, time=time.time(), secs=round(time.time() - t0, 1), result=worst, checks=checks,
                device=d, ports=ports, onvif=onv, streams=streams,
                link=eth and dict(speed=eth.get("speed"), duplex=eth.get("duplex"), iface=eth.get("name"),
                                  phone_ip=eth.get("ip")))


# ---------------------------------------------------------------- diagnóstico guiado


def diagnose(ip=""):
    steps = []
    ifs = all_ifaces()
    eth = eth_iface(ifs)
    steps += link_checks(eth)
    if not eth or eth.get("carrier") is False:
        return dict(steps=steps, stop=True)
    others = [i for i in ifs if i["kind"] in ("wifi", "movil", "vpn") and i["ip"]]
    if others:
        steps.append(_chk("other", "Wi‑Fi / datos móviles", "warn",
                          "Activos: " + ", ".join("%s (%s)" % (i["name"], i["ip"]) for i in others),
                          "Desactiva Wi‑Fi, datos móviles y VPN: Android puede enviar el tráfico por ellos."))
    if not eth.get("ip"):
        steps.append(_chk("ip", "IP del móvil", "fail", "El adaptador no tiene IP (no hay DHCP en esta red)",
                          "Samsung: Ajustes → Conexiones → Más ajustes → Ethernet → IP estática. Otros móviles: "
                          "conecta a un switch con router/DHCP. La búsqueda de cámaras por IPv6 sigue funcionando."))
    else:
        steps.append(_chk("ip", "IP del móvil", "ok", "%s/%s%s" % (eth["ip"], eth["prefix"],
                          (" · puerta de enlace " + eth["gateway"]) if eth.get("gateway") else "")))
        if eth.get("gateway"):
            r = ping_many([eth["gateway"]], 1.0).get(eth["gateway"])
            steps.append(_chk("gw", "Router / puerta de enlace", "ok" if r is not None else "warn",
                              ("Responde en %.1f ms" % r) if r is not None else "No responde",
                              "" if r is not None else "El router no responde: revisa el uplink del switch."))
    disc = discover(2.5)
    devs = disc["devices"]
    net = _subnet_of(eth)
    if devs:
        other = [x for x in devs if x.get("same_subnet") is False]
        dups = sorted({x["ip"] for x in devs if x.get("dup_ip")})
        fact = [x for x in devs if x.get("factory_ip")]
        noact = [x for x in devs if x.get("activated") is False]
        steps.append(_chk("disc", "Cámaras encontradas", "ok", "%d equipos (ONVIF/SADP)" % len(devs)))
        if other:
            steps.append(_chk("disc_sub", "Cámaras en otra subred", "warn",
                              ", ".join(x["ip"] for x in other[:8]),
                              "No se ven desde %s. Cambia la IP de la cámara o la del móvil." % net))
        if dups:
            steps.append(_chk("disc_dup", "IP duplicadas", "fail", ", ".join(dups),
                              "Varios equipos con la misma IP: desconéctalos de uno en uno y cambia la IP."))
        if fact:
            steps.append(_chk("disc_fact", "Cámaras con IP de fábrica", "warn",
                              ", ".join("%s (%s)" % (x["ip"], x["factory_ip"]) for x in fact[:6]),
                              "Cámbialas antes de añadir otra igual."))
        if noact:
            steps.append(_chk("disc_act", "Cámaras sin activar", "fail", ", ".join(x["ip"] for x in noact),
                              "Actívalas desde el navegador o el grabador."))
    else:
        steps.append(_chk("disc", "Cámaras encontradas", "warn", "Ninguna respondió a ONVIF/SADP",
                          "Puede que tengan ONVIF/multicast desactivado. Usa el escáner de IPs."))
    if ip:
        r = ping_many([ip], 1.0).get(ip)
        found = DISCOVERED.get(ip)
        if r is None:
            fix = "Comprueba que está alimentada (PoE) y la IP."
            if net and ipaddress.IPv4Address(ip) not in net:
                fix = "La IP %s no es de la red del móvil (%s): no se puede alcanzar." % (ip, net)
            elif not found and devs:
                fix += " Puede que la cámara tenga otra IP: mira la lista de encontradas."
            steps.append(_chk("tping", "Ping a %s" % ip, "fail", "Sin respuesta", fix))
        else:
            steps.append(_chk("tping", "Ping a %s" % ip, "ok", "%.1f ms" % r))
            op = [p for p in QUICK_PORTS if tcp_open(ip, p, 0.8)]
            steps.append(_chk("tports", "Servicios de %s" % ip, "ok" if op else "warn",
                              ", ".join("%d %s" % (p, PORTS.get(p, "")) for p in op) or "Ningún puerto típico abierto",
                              "" if op else "Haz un escaneo completo de puertos."))
    return dict(steps=steps, devices=devs)



# ---------------------------------------------------------------- tarjeta de red (IP)

_ROOT = None


def has_root():
    """True si 'su' funciona (móvil rooteado). Se comprueba una sola vez."""
    global _ROOT
    if _ROOT is None:
        out = run(["su", "-c", "id -u"], timeout=15)
        _ROOT = out.strip() == "0"
    return _ROOT


def su(cmd):
    try:
        r = subprocess.run(["su", "-c", cmd], capture_output=True, text=True, timeout=10)
        return r.returncode, (r.stdout + r.stderr).strip()
    except Exception as e:
        return 1, str(e)


def iface_addrs(name):
    out = run(["ip", "-o", "-4", "addr", "show", "dev", name])
    return re.findall(r"inet ([\d.]+/\d+)", out)


def netcfg_state():
    ifs = all_ifaces()
    cur = eth_iface(ifs)
    lst = []
    for i in ifs:
        if i["kind"] in ("ethernet", "wifi", "usb-tether", "otra") or i["name"] == (cur or {}).get("name"):
            lst.append(dict(name=i["name"], kind=i["kind"], ip=i["ip"], prefix=i["prefix"], carrier=i["carrier"],
                            speed=i["speed"], mac=i["mac"], addrs=iface_addrs(i["name"]) or (
                                ["%s/%s" % (i["ip"], i["prefix"])] if i["ip"] else [])))
    return dict(root=has_root(), selected=SELECTED_IFACE, current=(cur or {}).get("name"), ifaces=lst)


def _net_of(ip, prefix):
    return str(ipaddress.IPv4Network("%s/%d" % (ip, int(prefix)), strict=False))


def netcfg_apply(b):
    """Cambia la IP de la tarjeta. Requiere root salvo 'select' y 'settings'."""
    global SELECTED_IFACE
    action = b.get("action")
    if action == "select":
        SELECTED_IFACE = b.get("iface") or None
        return dict(ok=True, msg="Tarjeta seleccionada: %s" % (SELECTED_IFACE or "automática"))
    if action == "settings":
        for cmd in (["am", "start", "-a", "android.settings.WIRELESS_SETTINGS"],
                    ["am", "start", "-a", "android.settings.SETTINGS"]):
            try:
                if subprocess.run(cmd, capture_output=True, timeout=6).returncode == 0:
                    return dict(ok=True, msg="Abriendo los ajustes de red de Android")
            except Exception:
                pass
        return dict(ok=False, msg="No se pudieron abrir los ajustes")
    iface = b.get("iface") or (eth_iface() or {}).get("name")
    if not iface or not re.match(r"^[\w.\-@]+$", iface):
        raise ValueError("Tarjeta no válida")
    if not has_root():
        return dict(ok=False, root=False,
                    msg="Android solo permite cambiar la IP con el móvil rooteado. Usa «Abrir ajustes de red».")
    log = []

    def do(cmd):
        rc, out = su(cmd)
        log.append("$ %s%s" % (cmd, ("\n" + out) if out else ""))
        return rc

    if action in ("static", "add", "del"):
        ip = str(ipaddress.IPv4Address(b["ip"].strip()))
        prefix = int(b.get("prefix", 24))
        if not 1 <= prefix <= 32:
            raise ValueError("Prefijo 1–32")
        net = _net_of(ip, prefix)
        if action == "static":
            for a in iface_addrs(iface):
                do("ip addr del %s dev %s" % (a, iface))
        if action == "del":
            do("ip addr del %s/%d dev %s" % (ip, prefix, iface))
            do("ip rule del to %s lookup main pref 5000" % net)
            do("ip route del %s dev %s table main" % (net, iface))
        else:
            do("ip link set %s up" % iface)
            rc = do("ip addr add %s/%d dev %s" % (ip, prefix, iface))
            # Android enruta por tablas propias: forzamos que esta subred use la tarjeta
            do("ip route replace %s dev %s src %s table main" % (net, iface, ip))
            do("ip rule del to %s lookup main pref 5000" % net)
            do("ip rule add to %s lookup main pref 5000" % net)
            gw = (b.get("gw") or "").strip()
            if action == "static" and gw:
                ipaddress.IPv4Address(gw)
                do("ip route replace default via %s dev %s table main" % (gw, iface))
        ok = action == "del" or any(a.startswith(ip + "/") for a in iface_addrs(iface))
        return dict(ok=ok, root=True, log="\n".join(log),
                    msg=("IP %s/%d %s en %s" % (ip, prefix, "quitada" if action == "del" else "aplicada", iface))
                    if ok else "No se pudo aplicar la IP (mira el registro)")
    if action == "dhcp":
        for a in iface_addrs(iface):
            net = _net_of(*a.split("/"))
            do("ip rule del to %s lookup main pref 5000" % net)
            do("ip addr del %s dev %s" % (a, iface))
        do("ip link set %s down" % iface)
        time.sleep(1)
        do("ip link set %s up" % iface)
        return dict(ok=True, root=True, log="\n".join(log),
                    msg="Tarjeta reiniciada: Android volverá a pedir IP por DHCP en unos segundos")
    raise ValueError("Acción no válida")


# ---------------------------------------------------------------- HTTP


def api_info():
    ifs = all_ifaces()
    eth = eth_iface(ifs)
    others = [i for i in ifs if i["kind"] in ("wifi", "movil", "vpn") and i["ip"]]
    return dict(version=VERSION, eth=eth, work=work_iface(ifs), ifaces=ifs, others_active=others,
                default_src=default_src_ip(), icmp="socket" if ICMP_SOCK else "comando ping",
                time=time.time())


class Handler(BaseHTTPRequestHandler):
    server_version = "CCTVTester/" + VERSION

    def log_message(self, *a):
        pass

    def _send(self, code, body, ctype="application/json; charset=utf-8"):
        if not isinstance(body, (bytes, bytearray)):
            body = json.dumps(body, ensure_ascii=False).encode()
        self.send_response(code)
        self.send_header("Content-Type", ctype)
        self.send_header("Content-Length", str(len(body)))
        self.send_header("Cache-Control", "no-store")
        self.end_headers()
        self.wfile.write(body)

    def _speed_down(self, n):
        n = max(0, min(n, 10_000_000_000))
        self.send_response(200)
        self.send_header("Content-Type", "application/octet-stream")
        self.send_header("Content-Length", str(n))
        self.send_header("Cache-Control", "no-store")
        self.end_headers()
        sent = 0
        try:
            while sent < n:
                k = min(len(_BLOB), n - sent)
                self.wfile.write(_BLOB[:k])
                sent += k
        except (BrokenPipeError, ConnectionResetError, OSError):
            pass

    def _speed_up(self):
        n = int(self.headers.get("Content-Length") or 0)
        got = 0
        try:
            while got < n:
                c = self.rfile.read(min(65536, n - got))
                if not c:
                    break
                got += len(c)
        except OSError:
            self.close_connection = True
            return
        self._send(200, {"bytes": got})

    def _live(self, cid, quality, width, fps):
        c = VIEW.get(cid)
        if not c:
            return self._send(404, {"error": "cámara no encontrada"})
        if not shutil.which("ffmpeg"):
            return self._send(400, {"error": "Falta ffmpeg (pkg install ffmpeg)"})
        url = _with_creds((c["sub"] if quality == "sub" and c.get("sub") else c["main"]), c["user"], c["pwd"])
        width = max(160, min(1920, width))
        fps = max(1, min(25, fps))
        p = subprocess.Popen(["ffmpeg", "-nostdin", "-loglevel", "error"] + _ff_input(url) + ["-an",
                              "-vf", "scale=%d:-2" % width, "-r", str(fps), "-q:v", "6", "-f", "mpjpeg", "pipe:1"],
                             stdout=subprocess.PIPE, stderr=subprocess.DEVNULL)
        self.send_response(200)
        self.send_header("Content-Type", "multipart/x-mixed-replace;boundary=ffmpeg")
        self.send_header("Cache-Control", "no-store")
        self.end_headers()
        try:
            while True:
                chunk = p.stdout.read1(65536) if hasattr(p.stdout, "read1") else p.stdout.read(4096)
                if not chunk:
                    break
                self.wfile.write(chunk)
        except (BrokenPipeError, ConnectionResetError, OSError):
            pass
        finally:
            p.kill()
            p.wait()

    def _body(self):
        n = int(self.headers.get("Content-Length") or 0)
        if not n:
            return {}
        try:
            return json.loads(self.rfile.read(n).decode())
        except Exception:
            return {}

    def do_GET(self):
        u = urlparse(self.path)
        q = {k: v[-1] for k, v in parse_qs(u.query).items()}
        try:
            if u.path in ("/", "/index.html"):
                return self._send(200, HTML.encode(), "text/html; charset=utf-8")
            if u.path == "/icon.png" and ICON_B64 and not ICON_B64.startswith("__"):
                return self._send(200, base64.b64decode(ICON_B64), "image/png")
            if u.path == "/api/info":
                return self._send(200, api_info())
            if u.path == "/api/scan":
                return self._send(200, SCANNER.snapshot())
            if u.path == "/api/discover":
                return self._send(200, discover(min(10.0, float(q.get("wait", 3.5)))))
            if u.path == "/api/ports":
                ports = port_list(q.get("ports", "cctv"))
                ip = socket.gethostbyname(q["host"].strip())
                t0 = time.time()
                res = scan_ports(ip, ports, float(q.get("timeout", 0.8)))
                return self._send(200, dict(host=ip, scanned=len(ports), open=res,
                                            secs=round(time.time() - t0, 1)))
            if u.path == "/api/ping":
                return self._send(200, PINGER.snapshot(int(q.get("since", 0))))
            if u.path == "/api/netcfg":
                return self._send(200, netcfg_state())
            if u.path == "/api/speed":
                return self._send(200, SPEED.snapshot(float(q.get("since", 0))))
            if u.path == "/speed/down":
                return self._speed_down(int(q.get("bytes", 100_000_000)))
            if u.path == "/api/viewer":
                return self._send(200, dict(cams=viewer_public(), ffmpeg=bool(shutil.which("ffmpeg"))))
            if u.path == "/api/snap":
                return self._send(200, viewer_snapshot(q["id"]), "image/jpeg")
            if u.path == "/api/live":
                return self._live(q["id"], q.get("q", "sub"), int(q.get("w", 640)), int(q.get("fps", 8)))
            if u.path == "/api/update/check":
                return self._send(200, update_check())
            if u.path == "/api/quickping":
                ip = socket.gethostbyname(q["host"].strip())
                return self._send(200, dict(ip=ip, rtt=ping_many([ip], 1.0, 32).get(ip)))
            return self._send(404, {"error": "no encontrado"})
        except Exception as e:
            return self._send(400, {"error": str(e)})

    def do_POST(self):
        u = urlparse(self.path)
        if u.path == "/speed/up":
            return self._speed_up()
        b = self._body()
        try:
            if u.path == "/api/scan/start":
                SCANNER.start(b.get("range", ""), b.get("continuous", True), b.get("interval", 5),
                              b.get("timeout", 1.0), b.get("ports", True), b.get("size", 32))
                return self._send(200, {"ok": True})
            if u.path == "/api/scan/stop":
                SCANNER.stop()
                return self._send(200, {"ok": True})
            if u.path == "/api/ping/start":
                PINGER.start(b.get("host", ""), b.get("size", 32), b.get("interval", 1),
                             b.get("duration", 0), b.get("timeout", 1))
                return self._send(200, {"ok": True})
            if u.path == "/api/ping/stop":
                PINGER.stop()
                return self._send(200, {"ok": True})
            if u.path == "/api/netcfg":
                return self._send(200, netcfg_apply(b))
            if u.path == "/api/speed/start":
                SPEED.start(b.get("kind", "lan"), b.get("host", ""), b.get("port", 0), b.get("seconds", 8),
                            b.get("url", ""), b.get("user", ""), b.get("pass", ""))
                return self._send(200, {"ok": True})
            if u.path == "/api/speed/stop":
                SPEED.stop()
                return self._send(200, {"ok": True})
            if u.path == "/api/viewer/add":
                return self._send(200, viewer_add(b["ip"], b.get("user", ""), b.get("pass", ""), b.get("url", ""),
                                                  b.get("name", "")))
            if u.path == "/api/viewer/nvr":
                return self._send(200, viewer_nvr(b["ip"], b.get("user", ""), b.get("pass", ""), b.get("max", 32)))
            if u.path == "/api/viewer/clear":
                VIEW.clear()
                return self._send(200, {"ok": True})
            if u.path == "/api/viewer/del":
                VIEW.pop(str(b.get("id")), None)
                return self._send(200, {"ok": True})
            if u.path == "/api/update/apply":
                return self._send(200, update_apply())
            if u.path == "/api/deepsweep":
                return self._send(200, deep_sweep(b.get("prefixes")))
            if u.path == "/api/commission":
                return self._send(200, commission(b["ip"].strip(), b.get("user", ""), b.get("pass", ""),
                                                  b.get("stream", ""), int(b.get("count", 30))))
            if u.path == "/api/diagnose":
                return self._send(200, diagnose((b.get("ip") or "").strip()))
            if u.path == "/api/rtsp":
                return self._send(200, rtsp_check(b["url"], b.get("user", ""), b.get("pass", "")))
            if u.path == "/api/onvif/streams":
                return self._send(200, onvif_streams(b["ip"], b.get("user", ""), b.get("pass", ""),
                                                     b.get("url")))
            return self._send(404, {"error": "no encontrado"})
        except Exception as e:
            return self._send(400, {"error": str(e)})


# ---------------------------------------------------------------- actualizaciones

def _vtuple(v):
    return tuple(int(x) for x in re.findall(r"\d+", v or "0"))


def _fetch_update():
    if not UPDATE_URL.startswith("http"):
        raise ValueError("Esta versión no tiene configurado un enlace de actualización")
    url = re.sub(r"([?&])dl=0", r"\1dl=1", UPDATE_URL)
    opener = urllib.request.build_opener(urllib.request.ProxyHandler({}))
    # el CDN de raw.githubusercontent.com guarda copias ~5 min: se pide el último commit y se baja ese
    m = re.match(r"https://raw\.githubusercontent\.com/([^/]+)/([^/]+)/([^/]+)/(.+)$", url)
    if m:
        try:
            api = "https://api.github.com/repos/%s/%s/commits/%s" % m.group(1, 2, 3)
            rq = urllib.request.Request(api, headers={"User-Agent": "PulsePing/" + VERSION,
                                                      "Accept": "application/vnd.github.sha"})
            with opener.open(rq, timeout=10) as r:
                sha = r.read(100).decode().strip()
            if re.fullmatch(r"[0-9a-f]{40}", sha):
                url = "https://raw.githubusercontent.com/%s/%s/%s/%s" % (m.group(1), m.group(2), sha, m.group(4))
        except (OSError, ValueError):
            pass
    try:
        with opener.open(urllib.request.Request(url, headers={"User-Agent": "PulsePing/" + VERSION}), timeout=20) as r:
            data = r.read(20_000_000)
    except OSError as e:
        raise ValueError("Sin acceso a internet para buscar actualizaciones (conecta el Wi‑Fi un momento): %s" % e)
    m = re.search(rb'^VERSION = "([^"]+)"', data, re.M)
    if not m or b"class Handler" not in data:
        raise ValueError("El archivo descargado no es PulsePing")
    return m.group(1).decode(), data


def update_check():
    latest, _ = _fetch_update()
    return dict(current=VERSION, latest=latest, available=_vtuple(latest) > _vtuple(VERSION))


def update_apply():
    latest, data = _fetch_update()
    if _vtuple(latest) <= _vtuple(VERSION):
        return dict(ok=True, updated=False, current=VERSION, latest=latest, msg="Ya tienes la última versión (%s)" % VERSION)
    compile(data, "pulseping.py", "exec")          # que no esté corrupto
    me = os.path.abspath(sys.argv[0])
    tmp = me + ".new"
    with open(tmp, "wb") as f:
        f.write(data)
    try:
        import shutil as _sh
        _sh.copyfile(me, me + ".bak")               # copia de la versión anterior
    except OSError:
        pass
    os.replace(tmp, me)

    def restart():
        time.sleep(1.2)
        args = [a for a in sys.argv[1:] if a != "--no-open"] + ["--no-open"]
        os.execv(sys.executable, [sys.executable, me] + args)
    threading.Thread(target=restart, daemon=True).start()
    return dict(ok=True, updated=True, current=VERSION, latest=latest,
                msg="Actualizado a %s. Reiniciando…" % latest)


ICON_B64 = "__ICON_B64__"


def install_shortcut_icon():
    """Termux:Widget usa ~/.shortcuts/icons/<nombre del atajo>.png como icono del acceso directo."""
    if not ICON_B64 or ICON_B64.startswith("__"):
        return
    sc = os.path.expanduser("~/.shortcuts")
    if not os.path.isdir(sc):
        return
    try:
        data = base64.b64decode(ICON_B64)
        names = [f for f in os.listdir(sc) if os.path.isfile(os.path.join(sc, f)) and "pulse" in f.lower()] or ["PulsePing"]
        d = os.path.join(sc, "icons")
        os.makedirs(d, exist_ok=True)
        for n in names:
            fp = os.path.join(d, os.path.splitext(n)[0] + ".png")
            if not os.path.exists(fp) or open(fp, "rb").read() != data:
                with open(fp, "wb") as f:
                    f.write(data)
    except (OSError, ValueError):
        pass


def main():
    ap = argparse.ArgumentParser(description="PulsePing (Termux)")
    ap.add_argument("--port", type=int, default=8080)
    ap.add_argument("--lan", action="store_true", help="escuchar en todas las interfaces (no solo el móvil)")
    ap.add_argument("--no-open", action="store_true", help="no abrir el navegador")
    a = ap.parse_args()
    install_shortcut_icon()
    host = "0.0.0.0" if a.lan else "127.0.0.1"
    url = "http://127.0.0.1:%d" % a.port

    def open_browser():
        if a.no_open:
            return
        for cmd in (["termux-open-url", url], ["xdg-open", url]):
            try:
                subprocess.Popen(cmd, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
                break
            except Exception:
                continue

    try:
        srv = ThreadingHTTPServer((host, a.port), Handler)
    except OSError as e:
        if e.errno not in (98, 48, 10048):
            raise
        # el puerto está ocupado: ¿es otra copia de PulsePing ya abierta?
        try:
            with urllib.request.build_opener(urllib.request.ProxyHandler({})).open(url + "/api/info", timeout=3) as r:
                ours = "version" in json.loads(r.read().decode())
        except Exception:
            ours = False
        if ours:
            print("PulsePing ya está abierto en %s. Abriendo el navegador…" % url)
            open_browser()
            return
        print("El puerto %d está ocupado por otro programa. Prueba: python pulseping.py --port 8090" % a.port)
        sys.exit(1)
    srv.daemon_threads = True
    print("PulsePing %s  ->  %s   (Ctrl+C para salir)" % (VERSION, url))
    print("Ping: %s" % ("socket ICMP" if ICMP_SOCK else "comando 'ping' del sistema"))
    open_browser()
    try:
        srv.serve_forever()
    except KeyboardInterrupt:
        print("\nSaliendo…")


if __name__ == "__main__":
    main()
