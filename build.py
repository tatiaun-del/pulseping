#!/usr/bin/env python3
"""Genera pulseping.py (un solo archivo) a partir de src/server.py + src/ui.html."""
import json, os, re, sys
here = os.path.dirname(os.path.abspath(__file__))
srv = open(os.path.join(here, "src", "server.py"), encoding="utf-8").read()
ui = open(os.path.join(here, "src", "ui.html"), encoding="utf-8").read()
ns = {}
code = srv.split("# ---------------------------------------------------------------- interfaces")[0]
exec(compile(code.replace('HTML = r"""__UI_HTML__"""', ''), "oui", "exec"), ns)
# logo oficial: si existe src/logo.svg o src/logo.png se incrusta tal cual (sin modificar)
import base64
logo = ""
for fn, mt in (("logo.svg", "image/svg+xml"), ("logo.png", "image/png"), ("logo.webp", "image/webp")):
    fp = os.path.join(here, "src", fn)
    if os.path.exists(fp):
        logo = '<img src="data:%s;base64,%s" alt="Pulsar Vertex">' % (mt, base64.b64encode(open(fp, "rb").read()).decode())
        break
ui = ui.replace("__BRAND_LOGO__", logo)
# logos de fabricantes (favicons oficiales de sus webs) para la lista de Fábrica
fl = {}
ld = os.path.join(here, "src", "logos")
if os.path.isdir(ld):
    for fn in sorted(os.listdir(ld)):
        if fn.endswith(".png"):
            fl[fn[:-4]] = "data:image/png;base64," + base64.b64encode(open(os.path.join(ld, fn), "rb").read()).decode()
ui = ui.replace("__FAB_LOGOS__", json.dumps(fl))
# fondo de hexágonos: si existe src/hex.(png|jpg|webp|svg) se usa tal cual; si no, un patrón suave
hexbg, hexsz = None, "100% auto"
for fn, mt in (("hex.png", "image/png"), ("hex.jpg", "image/jpeg"), ("hex.webp", "image/webp"), ("hex.svg", "image/svg+xml")):
    fp = os.path.join(here, "src", fn)
    if os.path.exists(fp):
        hexbg = "data:%s;base64,%s" % (mt, base64.b64encode(open(fp, "rb").read()).decode())
        break
if not hexbg:
    svg = ('<svg xmlns="http://www.w3.org/2000/svg" width="56" height="100" viewBox="0 0 56 100">'
           '<path d="M28 66L0 50L0 16L28 0L56 16L56 50L28 66L28 100" fill="none" stroke="#49D0FF" stroke-opacity=".07" stroke-width="1"/>'
           '<path d="M28 0L28 34L0 50L0 84L28 100L56 84L56 50L28 34" fill="none" stroke="#49D0FF" stroke-opacity=".045" stroke-width="1"/></svg>')
    hexbg = "data:image/svg+xml;base64," + base64.b64encode(svg.encode()).decode()
    hexsz = "56px 100px"
ui = ui.replace("__HEX_BG__", hexbg).replace("__HEX_SIZE__", hexsz)
# traducción al inglés
jf = os.path.join(here, "src", "i18n_en.json")
ui = ui.replace("__I18N_EN__", json.dumps(json.load(open(jf, encoding="utf-8")), ensure_ascii=False) if os.path.exists(jf) else "{}")
# tipografía de la marca (Audiowide, licencia OFL) incrustada para que funcione sin internet
ff = os.path.join(here, "src", "audiowide.woff2")
ui = ui.replace("__BRAND_FONT__", ("data:font/woff2;base64," + base64.b64encode(open(ff, "rb").read()).decode()) if os.path.exists(ff) else "")
ui = ui.replace("__OUI_JSON__", json.dumps(ns["OUI"], ensure_ascii=False))
assert '"""' not in ui
uf = os.path.join(here, "src", "update_url.txt")
upd = open(uf).read().strip() if os.path.exists(uf) else ""
assert '"' not in upd
srv = srv.replace("__UPDATE_URL__", upd)
icf = os.path.join(here, "src", "icon.png")
srv = srv.replace('"__ICON_B64__"', '"%s"' % (base64.b64encode(open(icf, "rb").read()).decode() if os.path.exists(icf) else ""))
out = srv.replace("__UI_HTML__", ui)
dst = os.path.join(here, "pulseping.py")
open(dst, "w", encoding="utf-8").write(out)
# versión demo (para ver la interfaz en un navegador sin Termux)
open(os.path.join(here, "pulseping_demo.html"), "w", encoding="utf-8").write(
    ui.replace("<head>", "<head><script>window.__PULSEPING_DEMO__=true</script>", 1).replace(
        "<title>PulsePing</title>", "<title>PulsePing</title>\n<meta name=\"claude:search\" content=\"Demo interactiva de "
        "PulsePing, herramienta para técnicos de CCTV en el móvil. Ping continuo a rangos de IP con 30 LEDs "
        "naranja/azul, búsqueda de cámaras ONVIF y Hikvision, alta de cámaras con informe, diagnóstico de averías "
        "y cambio de IP de la tarjeta de red. Similar a PingInfoView, en tema azul marino.\">", 1))
print("OK ->", dst, len(out) // 1024, "KB")
