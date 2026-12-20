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

VERSION = "1.7"
# enlace de descarga de la última versión (lo rellena build.py desde update_url.txt)
UPDATE_URL = "https://raw.githubusercontent.com/tatiaun-del/pulseping/main/pulseping.py"
HTML = r"""<!DOCTYPE html>
<html lang="es">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1, viewport-fit=cover">
<meta name="theme-color" content="#071B37">
<title>PulsePing</title>
<style>
:root{
  --navy:#071B37; --navy2:#0B2447; --card:#0E2A52; --line:#1B3B68; --line2:#24497D;
  --cyan:#49D0FF; --silver:#7FC6DA; --orange:#FFA600; --red:#FF5A5F; --text:#E8F1F8; --mute:#8FA9C4;
  --head:"Montserrat","Inter",system-ui,-apple-system,"Segoe UI",Roboto,sans-serif;
  --body:"Inter",system-ui,-apple-system,"Segoe UI",Roboto,sans-serif;
  --mono:ui-monospace,"Roboto Mono",Menlo,Consolas,monospace;
}
*{box-sizing:border-box;-webkit-tap-highlight-color:transparent}
html,body{margin:0;background:var(--navy);color:var(--text);font:15px/1.4 var(--body)}
body{padding-bottom:calc(64px + env(safe-area-inset-bottom))}
h1,h2,h3{font-family:var(--head);margin:0;letter-spacing:.01em}
h2{font-size:17px;font-weight:700}
h3{font-size:14px;font-weight:700;color:var(--silver);text-transform:uppercase;letter-spacing:.06em}
button,input,select{font:inherit;color:inherit}
a{color:var(--cyan)}
.mono{font-family:var(--mono)}
.mute{color:var(--mute)}
.small{font-size:12.5px}

/* cabecera */
header{position:sticky;top:0;z-index:20;display:flex;align-items:center;gap:10px;padding:10px 14px;
  background:linear-gradient(#071B37 70%,rgba(7,27,55,.92));border-bottom:1px solid var(--line)}
.logo{font-family:var(--head);font-weight:800;font-size:19px;letter-spacing:.02em;display:flex;align-items:center;gap:8px}
.logo b{color:var(--orange)}
.logo i{width:12px;height:12px;border-radius:50%;background:var(--orange);box-shadow:0 0 10px var(--orange);display:inline-block}
.pill{margin-left:auto;display:flex;align-items:center;gap:7px;padding:6px 11px;border-radius:999px;border:1px solid var(--line2);
  background:var(--navy2);font-size:12.5px;cursor:pointer;white-space:nowrap;max-width:62vw;overflow:hidden;text-overflow:ellipsis}
.dot{width:9px;height:9px;border-radius:50%;background:var(--mute);flex:none}
.dot.ok{background:var(--cyan);box-shadow:0 0 6px var(--cyan)}
.dot.bad{background:var(--red)}
.dot.warn{background:var(--orange)}

main{padding:12px 12px 20px;max-width:760px;margin:0 auto}
section.tab{display:none}
section.tab.on{display:block}
.card{background:var(--card);border:1px solid var(--line);border-radius:14px;padding:12px;margin-bottom:12px}
.row{display:flex;gap:8px;align-items:center}
.wrap{flex-wrap:wrap}
.grow{flex:1;min-width:0}
label.f{display:block;font-size:12px;color:var(--mute);margin:0 0 4px 2px}
input[type=text],input[type=number],input[type=password],input[type=url],select{
  width:100%;background:var(--navy);border:1px solid var(--line2);border-radius:10px;padding:10px 11px;outline:none;min-height:44px}
input:focus,select:focus{border-color:var(--cyan)}
.btn{display:inline-flex;align-items:center;justify-content:center;gap:6px;min-height:44px;padding:0 16px;border-radius:10px;
  border:1px solid var(--line2);background:var(--navy2);cursor:pointer;font-weight:600;white-space:nowrap;text-decoration:none;color:var(--text)}
.btn:active{transform:scale(.97)}
.btn.pri{background:var(--orange);border-color:var(--orange);color:#1A1200}
.btn.cy{background:transparent;border-color:var(--cyan);color:var(--cyan)}
.btn.stop{background:var(--red);border-color:var(--red);color:#fff}
.btn.sm{min-height:36px;padding:0 12px;font-size:13.5px}
.btn[disabled]{opacity:.5;pointer-events:none}
.chk{display:flex;align-items:center;gap:8px;min-height:44px;cursor:pointer;user-select:none}
.chk input{width:20px;height:20px;accent-color:var(--orange)}

/* PulsePing */
.runbar{display:none;align-items:center;gap:8px;background:var(--card);border:1px solid rgba(255,166,0,.45);border-radius:12px;padding:6px 6px 6px 12px;font-size:13.5px}
.runbar .lamp-s{width:10px;height:10px;border-radius:50%;background:var(--orange);box-shadow:0 0 8px var(--orange);animation:bl 1.2s ease-in-out infinite}
@keyframes bl{50%{opacity:.35}}
#t-scan.running .runbar{display:flex}
#t-scan.running #cfgcard{display:none}
#t-scan.running.editing #cfgcard{display:block}
.ipbar{display:grid;grid-template-columns:1.5fr .8fr .8fr;gap:8px}
.ipbar .pref{font-family:var(--mono)}
.big{width:100%;min-height:54px;font-size:18px;font-family:var(--head);letter-spacing:.06em;font-weight:800}
.chips{display:flex;gap:6px;overflow-x:auto;padding-bottom:2px;scrollbar-width:none}
.chips::-webkit-scrollbar{display:none}
.chip{flex:none;padding:7px 12px;border-radius:999px;border:1px solid var(--line2);background:var(--navy);font-size:13px;cursor:pointer;white-space:nowrap}
.chip.on{border-color:var(--orange);color:var(--orange)}
.sumbar{display:flex;gap:12px;align-items:center;font-size:13px;margin:8px 2px 6px;white-space:nowrap}
.sumbar b{font-family:var(--head);font-size:18px}
.on-c{color:var(--orange)} .off-c{color:var(--cyan)}
.pages{display:flex;gap:6px;overflow-x:auto;margin:0 0 8px;scrollbar-width:none}
.pages::-webkit-scrollbar{display:none}
.pg{flex:none;padding:6px 10px;border-radius:8px;border:1px solid var(--line);font-size:12.5px;background:var(--navy2);cursor:pointer;font-family:var(--mono)}
.pg.on{border-color:var(--orange);background:#1d2a3a}
.pg small{color:var(--orange);margin-left:4px;font-weight:700}
.grid{display:grid;grid-template-columns:repeat(5,1fr);gap:6px}
.led{position:relative;border-radius:12px;border:1px solid var(--line);background:var(--navy2);aspect-ratio:1/0.95;
  display:flex;flex-direction:column;align-items:center;justify-content:center;gap:2px;cursor:pointer;padding:3px 2px;overflow:hidden}
.led .top{display:flex;align-items:center;gap:5px}
.led .st{display:flex;gap:6px;font-size:10px;font-family:var(--mono);line-height:1;height:11px}
.led .st .k{color:#FFC14D} .led .st .x{color:#7fb7ff}
.led .lamp{width:14px;height:14px;border-radius:50%;background:#13294A;border:1px solid #2a4a74}
.led .oct{font-family:var(--head);font-weight:800;font-size:17px;line-height:1}
.led .ms{font-size:10.5px;color:var(--mute);font-family:var(--mono);height:12px;line-height:12px;white-space:nowrap}
.led.up{border-color:rgba(255,166,0,.55);background:radial-gradient(circle at 50% 30%,rgba(255,166,0,.18),var(--navy2) 70%)}
.led.up .lamp{background:radial-gradient(circle at 35% 35%,#FFE1A0,var(--orange) 55%,#C77F00);border-color:#FFC14D;box-shadow:0 0 12px 2px rgba(255,166,0,.75)}
.led.up .oct{color:#FFD27A}
.led.down .lamp{background:radial-gradient(circle at 35% 35%,#9BE6FF,#2E8FC0 60%,#1B5E86);border-color:#49D0FF55;box-shadow:0 0 5px rgba(73,208,255,.35);opacity:.8}
.led.down .oct{color:var(--silver)}
.led.flap::after{content:"";position:absolute;top:6px;right:6px;width:7px;height:7px;border-radius:50%;background:var(--red);box-shadow:0 0 5px var(--red)}
.led.pulse .lamp{animation:pl .5s ease-out}
@keyframes pl{from{transform:scale(1.35)}to{transform:scale(1)}}
.led .tag{width:100%;text-align:center;line-height:1.1;font-size:9.5px;color:var(--silver);white-space:nowrap;overflow:hidden;text-overflow:ellipsis;padding:0 3px}
.legend{display:flex;gap:14px;font-size:12px;color:var(--mute);margin-top:8px;flex-wrap:wrap}
.legend span{display:inline-flex;align-items:center;gap:5px}
.lg{width:10px;height:10px;border-radius:50%}

.ist{display:grid;grid-template-columns:repeat(3,1fr);gap:6px;margin-top:10px}
.ist div{background:var(--navy);border:1px solid var(--line);border-radius:10px;padding:6px 8px;display:grid;grid-template-columns:auto 1fr;column-gap:6px;align-items:center}
.ist .ii{grid-row:span 2;font-size:16px;width:20px;text-align:center;color:var(--silver)}
.ist .ii.k{color:var(--orange)} .ist .ii.x{color:var(--cyan)} .ist .ii.r{color:var(--red)}
.ist b{font-family:var(--head);font-size:15px;line-height:1.1;white-space:nowrap;overflow:hidden;text-overflow:ellipsis}
.ist span:last-child{font-size:10.5px;color:var(--mute);line-height:1.1}
/* listas y checks */
.list>div{padding:10px 2px;border-bottom:1px solid var(--line)}
.list>div:last-child{border-bottom:none}
.ck{display:grid;grid-template-columns:26px 1fr;gap:8px;padding:9px 0;border-bottom:1px solid var(--line)}
.ck:last-child{border-bottom:none}
.ck .ic{width:24px;height:24px;border-radius:50%;display:flex;align-items:center;justify-content:center;font-weight:800;font-size:13px}
.ic.ok{background:rgba(73,208,255,.15);color:var(--cyan);border:1px solid var(--cyan)}
.ic.warn{background:rgba(255,166,0,.15);color:var(--orange);border:1px solid var(--orange)}
.ic.fail{background:rgba(255,90,95,.15);color:var(--red);border:1px solid var(--red)}
.ic.skip{color:var(--mute);border:1px solid var(--line2)}
.ck .fix{font-size:12.5px;color:var(--silver);margin-top:2px}
.verdict{border-radius:12px;padding:12px;font-family:var(--head);font-weight:800;font-size:17px;text-align:center;margin-bottom:8px}
.verdict.ok{background:rgba(73,208,255,.12);color:var(--cyan);border:1px solid var(--cyan)}
.verdict.warn{background:rgba(255,166,0,.12);color:var(--orange);border:1px solid var(--orange)}
.verdict.fail{background:rgba(255,90,95,.12);color:var(--red);border:1px solid var(--red)}
.badge{display:inline-block;font-size:11px;padding:2px 7px;border-radius:6px;border:1px solid var(--line2);color:var(--silver);margin:2px 4px 0 0}
.badge.o{border-color:var(--orange);color:var(--orange)} .badge.r{border-color:var(--red);color:var(--red)} .badge.c{border-color:var(--cyan);color:var(--cyan)}
.cam h4{margin:0 0 2px;font-family:var(--head);font-size:15px}
.kv{display:grid;grid-template-columns:auto 1fr;gap:3px 12px;font-size:13px}
.kv dt{color:var(--mute)} .kv dd{margin:0;font-family:var(--mono);word-break:break-all}
.seg{display:flex;background:var(--navy);border:1px solid var(--line2);border-radius:10px;padding:3px;gap:3px}
.seg button{flex:1;border:0;background:transparent;border-radius:8px;min-height:36px;cursor:pointer;font-weight:600;font-size:13.5px;color:var(--mute)}
.seg button.on{background:var(--line2);color:var(--text)}
canvas{width:100%;height:170px;display:block;background:var(--navy);border-radius:10px;border:1px solid var(--line)}
.stats{display:grid;grid-template-columns:repeat(4,1fr);gap:6px;margin-top:8px}
.stats div{background:var(--navy);border:1px solid var(--line);border-radius:10px;padding:7px;text-align:center}
.stats b{display:block;font-family:var(--head);font-size:16px}
.stats span{font-size:11px;color:var(--mute)}
.ev{display:flex;gap:8px;font-size:13px;padding:6px 0;border-bottom:1px solid var(--line)}
.ev:last-child{border:0}
.empty{padding:22px 10px;text-align:center;color:var(--mute);font-size:14px}
.warnbox{border:1px solid var(--orange);background:rgba(255,166,0,.08);border-radius:12px;padding:10px 12px;font-size:13.5px;margin-bottom:12px}
.spin{width:18px;height:18px;border:2px solid rgba(255,255,255,.25);border-top-color:currentColor;border-radius:50%;animation:sp 0.8s linear infinite}
@keyframes sp{to{transform:rotate(360deg)}}
.pair{display:grid;grid-template-columns:28px 1fr;gap:4px 8px;align-items:center;font-size:13px}
.wire{height:14px;border-radius:7px;border:1px solid #0006}

/* navegación inferior */
nav{position:fixed;left:0;right:0;bottom:0;z-index:30;display:grid;grid-template-columns:repeat(5,1fr);background:#06162D;
  border-top:1px solid var(--line);padding-bottom:env(safe-area-inset-bottom)}
nav button{border:0;background:transparent;min-height:60px;display:flex;flex-direction:column;align-items:center;justify-content:center;gap:4px;
  color:var(--mute);font-size:11.5px;font-weight:600;cursor:pointer}
nav button svg{width:23px;height:23px}
nav button.on{color:var(--orange)}

/* hoja inferior */
#shade{position:fixed;inset:0;background:rgba(2,10,22,.6);z-index:40;display:none}
#sheet{position:fixed;left:0;right:0;bottom:0;z-index:41;background:var(--navy2);border-top:1px solid var(--line2);border-radius:18px 18px 0 0;
  max-height:86vh;overflow:auto;padding:8px 14px calc(18px + env(safe-area-inset-bottom));transform:translateY(105%);transition:transform .22s ease-out}
#sheet.on{transform:none}
#sheet .grab{width:42px;height:5px;border-radius:3px;background:var(--line2);margin:4px auto 12px}
.acts{display:grid;grid-template-columns:1fr 1fr;gap:8px;margin-top:12px}
.dacts{display:flex;gap:6px;margin-top:10px}
#discbtn{flex:none;font-weight:800;padding:0 16px}
#pulsebtn{flex:1;font-weight:800;letter-spacing:.08em;margin-left:auto}
.dd{position:relative}
.ddbtn{display:flex;align-items:center;width:100%;min-height:38px;padding:6px 12px;border-radius:10px;border:1px solid var(--line2);background:transparent;color:inherit;font:inherit;font-size:14px;text-align:left;cursor:pointer}
.ddarr{opacity:.6;transition:transform .15s} .dd.open .ddarr{transform:rotate(180deg)}
.ddlist{position:absolute;left:0;right:0;top:calc(100% + 4px);z-index:30;max-height:300px;overflow:auto;background:#0b2547;border:1px solid var(--line2);border-radius:10px;box-shadow:0 10px 28px rgba(0,0,0,.45)}
.ddi{display:flex;align-items:center;gap:8px;padding:10px 12px;min-height:42px;font-size:14px;border-top:1px solid var(--line);cursor:pointer}
.ddi:first-child{border-top:0} .ddi.on{color:var(--orange)} .ddi.add{color:var(--cyan)}
.ddx{background:none;border:0;color:var(--red);font-size:14px;padding:4px 6px;cursor:pointer}
#t-cams .row .grow{min-width:0}
.onets .chip{font-size:12px;padding:3px 9px}
.dlist{padding:0;overflow:hidden}
.dl{border-top:1px solid var(--line)} .dl:first-child{border-top:0}
.dlh{display:flex;align-items:center;gap:8px;padding:10px 12px;cursor:pointer;min-height:44px}
.dlh .dot{flex:none}
.dlh .ip{font-family:var(--mono,monospace);font-size:13px;flex:none;min-width:104px}
.dlh .nm{flex:1;min-width:0;font-size:13px;white-space:nowrap;overflow:hidden;text-overflow:ellipsis;color:var(--silver)}
.dlh .ty{flex:none;font-size:10px;padding:2px 6px;border-radius:5px;border:1px solid var(--line2);color:var(--silver);text-transform:uppercase;letter-spacing:.04em}
.dlh .ty.r{border-color:var(--red);color:var(--red)}
.dlh .chev{flex:none;opacity:.5;transition:transform .15s}
.dl.open .chev{transform:rotate(90deg)}
.dlb{display:none;padding:0 12px 12px}
.dl.open .dlb{display:block}
.dl.open{background:rgba(73,208,255,.04)}
.dacts .btn{flex:1 1 0;min-width:0;padding:7px 4px;font-size:12px;white-space:nowrap;text-align:center;justify-content:center}
#toast{position:fixed;left:50%;bottom:84px;transform:translateX(-50%);background:#132f58;border:1px solid var(--line2);padding:9px 14px;border-radius:10px;
  z-index:50;font-size:13.5px;opacity:0;transition:opacity .2s;pointer-events:none;max-width:90vw}
#toast.on{opacity:1}
.demo{background:var(--orange);color:#1A1200;text-align:center;font-size:12px;font-weight:700;padding:3px}
/* marca */
.brand{display:flex;align-items:center;gap:10px;min-width:0}
.brand img{height:30px;width:auto;display:block}
.brand .by{font-family:var(--head);font-size:9.5px;letter-spacing:.18em;color:var(--silver);text-transform:uppercase;line-height:1;margin-top:3px}
.brand .wm{display:flex;flex-direction:column}
/* segmentos desplazables */
.seg.scroll{overflow-x:auto;scrollbar-width:none}
.seg.scroll::-webkit-scrollbar{display:none}
.seg.scroll button{flex:none;padding:0 13px}
/* velocidad */
.spnow{display:flex;align-items:baseline;justify-content:center;gap:8px;padding:6px 0 10px}
.spnow b{font-family:var(--head);font-weight:800;font-size:52px;line-height:1;color:var(--orange);font-variant-numeric:tabular-nums}
.spnow span{color:var(--mute);font-size:15px}
.spph{text-align:center;font-size:12.5px;color:var(--silver);letter-spacing:.08em;text-transform:uppercase;min-height:16px}
.tip{font-size:12.5px;color:var(--mute);margin:8px 2px 10px}
/* visor */
.vgrid{display:grid;gap:6px;grid-template-columns:1fr 1fr}
.vgrid.one{grid-template-columns:1fr}
.vgrid.nine{grid-template-columns:1fr 1fr 1fr;gap:4px}
.vgrid.nine .vbtn{display:none}
.vgrid.nine .vbar{padding:3px 5px;font-size:10.5px}
.vt img{cursor:pointer}
.vt{position:relative;background:#020A16;border:1px solid var(--line);border-radius:12px;overflow:hidden;aspect-ratio:16/9}
.vt img{width:100%;height:100%;object-fit:contain;display:block}
.vt .vbar{position:absolute;left:0;right:0;bottom:0;display:flex;align-items:center;gap:6px;padding:5px 7px;font-size:11.5px;
  background:linear-gradient(transparent,rgba(2,10,22,.85))}
.vt .vbar b{font-weight:600;white-space:nowrap;overflow:hidden;text-overflow:ellipsis}
.vt .vbtn{border:0;background:rgba(7,27,55,.75);color:var(--text);border-radius:7px;min-width:30px;height:26px;padding:0 6px;flex:none;cursor:pointer;font-size:13px}
.vt .vmsg{position:absolute;inset:0;display:flex;align-items:center;justify-content:center;text-align:center;padding:10px;font-size:12px;color:var(--mute)}
.vt .live{width:7px;height:7px;border-radius:50%;background:var(--orange);box-shadow:0 0 6px var(--orange);flex:none}
.vt:fullscreen{border:0;border-radius:0;aspect-ratio:auto}
.vempty{grid-column:1/-1;aspect-ratio:auto}
@media (min-width:600px){ .grid{gap:10px} .led .oct{font-size:20px} }
/* ---- limpieza: más compacto ---- */
html,body{font-size:14px}
.card{padding:10px 11px;margin-bottom:8px;border-radius:12px;background:rgba(14,42,82,.55);border-color:rgba(36,73,125,.6)}
h2{font-size:15.5px}
h3{font-size:12px}
label.f{font-size:11px;margin-bottom:3px}
input,select{min-height:40px;padding:7px 10px;border-radius:9px}
.btn{min-height:40px}
.btn.sm{min-height:36px}
.big{min-height:46px;font-size:16px}
.seg button{min-height:34px;font-size:13px}
.chip{padding:6px 11px;font-size:12.5px}
.tip{margin:6px 2px 8px;font-size:12px}
.legend{font-size:11px;gap:10px;margin-top:6px}
.demo{font-size:11px;padding:2px}
.logo{font-size:17px}
.brand .by{font-size:8.5px}
.pill{font-size:12px;padding:5px 10px}
.stats b{font-size:15px}
.fab{display:grid;grid-template-columns:34px 1fr auto;gap:4px 10px;align-items:center;padding:9px 2px;border-bottom:1px solid var(--line)}
.fab .mk{width:34px;height:34px;border-radius:9px;display:flex;align-items:center;justify-content:center;font-family:var(--head);font-weight:800;font-size:13px;color:#fff}
.fab b{font-family:var(--head);font-size:14px}
.fab .ip{font-family:var(--mono);font-size:13px;color:var(--orange)}
.fab .cr{font-size:12px;color:var(--silver)}
.fab .nt{grid-column:2/4;font-size:11.5px;color:var(--mute)}
.fab .ac{display:flex;gap:6px}
.fab .btn{min-height:32px;padding:0 10px;font-size:12.5px}
.chip.add{border-style:dashed;color:var(--mute)}
@media print{ nav,header,#sheet,#shade{display:none} }
</style>
</head>
<body>
<div id="updbar" class="demo" hidden onclick="showTab('tools');selTool('util')">Hay una versión nueva de PulsePing · toca para actualizar</div>
<div id="demobar" class="demo" hidden>DEMO · datos simulados</div>
<header>
  <div class="brand"><div class="wm"><div class="logo"><i></i><span>Pulse<b>Ping</b></span></div><div class="by">by Pulsar Vertex</div></div></div>
  <div class="pill" id="linkpill" onclick="showLink()"><span class="dot" id="linkdot"></span><span id="linktxt">Comprobando enlace…</span></div>
</header>

<main>
<!-- ============ PULSEPING ============ -->
<section class="tab on" id="t-scan">
  <div class="runbar" id="runbar">
    <span class="lamp-s"></span><span class="mono grow small" id="runtxt" style="white-space:nowrap;overflow:hidden;text-overflow:ellipsis"></span>
    <button class="btn sm" onclick="editScan()">Editar</button><button class="btn sm stop" onclick="togglePulse()">DETENER</button>
  </div>
  <div class="card" id="cfgcard">
    <div class="ipbar">
      <div><label class="f">Red (prefijo)</label><input type="text" id="pref" class="pref" value="192.168.1." inputmode="decimal" autocomplete="off"></div>
      <div><label class="f">Desde</label><input type="number" id="from" value="1" min="0" max="255" inputmode="numeric"></div>
      <div><label class="f">Hasta</label><input type="number" id="to" value="254" min="0" max="255" inputmode="numeric"></div>
    </div>
    <div class="dd" id="dd" style="margin-top:8px">
      <button type="button" class="ddbtn" id="ddbtn" onclick="toggleDD()" aria-haspopup="listbox" aria-expanded="false"><span class="grow" id="ddlbl">Rangos típicos</span><span class="ddarr">▾</span></button>
      <div class="ddlist" id="presets" role="listbox" hidden></div>
    </div>
    <div class="row" style="margin-top:8px;gap:8px">
      <label class="chk"><input type="checkbox" id="cont" checked> Continuo</label>
      <div class="row" style="gap:6px"><span class="small mute">cada</span>
        <input type="number" id="ival" value="2" min="1" max="3600" step="1" inputmode="numeric" style="width:52px;min-height:36px;padding:4px 6px;text-align:center"><span class="small mute">s</span></div>
      <button class="btn pri" id="pulsebtn" onclick="togglePulse()">PULSE</button>
    </div>
  </div>

  <div id="netwarn"></div>
  <div class="sumbar">
    <span><b class="on-c" id="nOn">0</b> online</span>
    <span><b class="off-c" id="nOff">0</b> offline</span>
    <span class="mute small" id="cyc"></span>
    <div class="seg" style="margin-left:auto;width:150px" id="flt">
      <button class="on" data-f="all">Todas</button><button data-f="up">On</button><button data-f="down">Off</button>
    </div>
  </div>
  <div class="pages" id="pages"></div>
  <div class="grid" id="grid"></div>
  <div class="legend">
    <span><i class="lg" style="background:var(--orange);box-shadow:0 0 6px var(--orange)"></i>On</span>
    <span><i class="lg" style="background:#2E8FC0"></i>Off</span>
    <span><i class="lg" style="background:var(--red)"></i>Se ha caído</span>
    <span><b style="color:#FFC14D">✔</b> OK seguidos · <b style="color:#7fb7ff">✖</b> fallos</span>
  </div>

  <div class="card" id="evcard" style="margin-top:8px" hidden>
    <div class="row"><h3 class="grow">Registro de caídas</h3>
      <button class="btn sm" onclick="exportCSV()">Exportar CSV</button></div>
    <div id="events" class="small" style="margin-top:6px"></div>
  </div>
</section>

<!-- ============ CÁMARAS ============ -->
<section class="tab" id="t-cams">
  <div class="card">
    <div class="row">
      <div class="grow"><input type="text" id="cuser" value="admin" autocomplete="off" autocapitalize="off" aria-label="Usuario" placeholder="Usuario"></div>
      <div class="grow"><input type="password" id="cpass" autocomplete="off" aria-label="Contraseña" placeholder="Contraseña"></div>
      <button class="btn pri" id="discbtn" onclick="discoverCams()">Buscar</button>
    </div>
    <div class="row" style="margin-top:8px">
      <div class="seg grow" id="camflt"><button class="on" data-f="all">Todas</button><button data-f="other">Otra red</button><button data-f="prob">Problemas</button></div>
      <button class="btn sm" id="deepbtn" onclick="deepSweep()" title="Barrido profundo (root)">Profundo</button>
    </div>
  </div>
  <div id="camlist"></div>
</section>

<!-- ============ VISOR ============ -->
<section class="tab" id="t-view">
  <div class="card">
    <div class="row"><h2 class="grow">Visor</h2>
      <div class="seg" id="vlay" style="width:150px"><button data-n="1">1</button><button class="on" data-n="4">4</button><button data-n="9">9</button></div></div>
    <div class="row" style="margin-top:8px">
      <div class="grow"><input type="text" id="vip" class="mono" placeholder="IP · 192.168.1.64" inputmode="decimal" aria-label="IP"></div>
    </div>
    <div class="row" style="margin-top:8px">
      <div class="grow"><input type="text" id="vuser" value="admin" autocapitalize="off" aria-label="Usuario" placeholder="Usuario"></div>
      <div class="grow"><input type="password" id="vpass" aria-label="Contraseña" placeholder="Contraseña"></div>
    </div>
    <details style="margin-top:6px"><summary class="small mute" style="cursor:pointer">URL RTSP manual</summary>
      <input type="text" id="vurl" class="mono" placeholder="rtsp://192.168.1.64:554/Streaming/Channels/101" style="margin-top:6px"></details>
    <div class="row" style="margin-top:8px">
      <button class="btn pri grow" id="vaddbtn" onclick="addView()">Ver cámara</button>
      <button class="btn cy grow" id="vnvrbtn" onclick="addNVR()">Grabador: todos</button>
    </div>
    <div id="vinfo" class="tip"></div>
  </div>
  <div class="row" id="vpages" style="margin-bottom:8px;flex-wrap:wrap;gap:6px"></div>
  <div id="vgrid" class="vgrid"></div>
</section>

<!-- ============ PUESTA EN MARCHA ============ -->
<section class="tab" id="t-comm">
  <div class="card">
    <h2>Alta de cámara</h2>
    <div class="tip">Prueba completa y la guarda en el informe de la obra.</div>
    <div class="row">
      <div style="width:44%"><input type="text" id="cmip" class="mono" inputmode="decimal" placeholder="IP" aria-label="IP de la cámara"></div>
      <div class="grow"><input type="text" id="cmname" placeholder="Nombre · CAM 03" aria-label="Nombre o ubicación"></div>
    </div>
    <div class="row" style="margin-top:8px">
      <div class="grow"><input type="text" id="cmuser" value="admin" autocapitalize="off" aria-label="Usuario" placeholder="Usuario"></div>
      <div class="grow"><input type="password" id="cmpass" aria-label="Contraseña" placeholder="Contraseña"></div>
    </div>
    <details style="margin-top:6px"><summary class="small mute">URL RTSP propia</summary>
      <input type="text" id="cmrtsp" class="mono" placeholder="rtsp://IP:554/..." style="margin-top:6px"></details>
    <button class="btn pri big" id="cmbtn" style="margin-top:10px" onclick="runCommission()">PROBAR CÁMARA</button>
  </div>
  <div id="cmres"></div>
</section>

<!-- ============ PRUEBAS ============ -->
<section class="tab" id="t-tools">
  <div class="seg scroll" id="toolseg" style="margin-bottom:12px">
    <button class="on" data-t="ping">Ping</button><button data-t="speed">Velocidad</button><button data-t="ports">Puertos</button><button data-t="rtsp">RTSP</button><button data-t="fab">Fábrica</button><button data-t="util">Utilidades</button><button data-t="rep">Informe</button>
  </div>

  <div data-tool="ping">
    <div class="card">
      <div class="row">
        <div class="grow"><label class="f">Equipo</label><input type="text" id="pghost" class="mono" placeholder="192.168.1.64" inputmode="decimal"></div>
        <div style="width:96px"><label class="f">Tamaño</label><select id="pgsize"><option>32</option><option>512</option><option selected>1000</option><option>1472</option><option>8000</option></select></div>
        <div style="width:90px"><label class="f">Cada</label><select id="pgint"><option value="0.1">0,1 s</option><option value="0.2">0,2 s</option><option value="0.5">0,5 s</option><option value="1" selected>1 s</option></select></div>
      </div>
      <div class="row" style="margin-top:10px">
        <button class="btn pri grow" id="pgbtn" onclick="togglePing()">Ping continuo</button>
        <button class="btn cy grow" onclick="cableTest()">Prueba de cable 60 s</button>
      </div>
    </div>
    <div class="card" id="pgcard" hidden>
      <div id="pgverdict"></div>
      <canvas id="chart" width="700" height="340"></canvas>
      <div class="stats" id="pgstats"></div>
      <div class="small mute" id="pgcount" style="margin-top:8px"></div>
    </div>
  </div>

  <div data-tool="speed" hidden>
    <div class="card">
      <div class="seg scroll" id="spkind">
        <button class="on" data-k="lan">Red local</button><button data-k="camera">Cámara</button><button data-k="iperf">iperf3</button><button data-k="internet">Internet</button>
      </div>
      <div class="tip" id="sphelp"></div>
      <div id="sp-host" class="row">
        <div class="grow"><label class="f" id="sphostlbl">IP del otro equipo</label><input type="text" id="sphost" class="mono" placeholder="192.168.1.20" inputmode="decimal"></div>
        <div style="width:92px"><label class="f">Puerto</label><input type="number" id="spport" class="mono" value="8080"></div>
      </div>
      <div id="sp-cam" hidden>
        <label class="f">IP o URL RTSP</label><input type="text" id="spcam" class="mono" placeholder="192.168.1.64  o  rtsp://…">
        <div class="row" style="margin-top:8px">
          <div class="grow"><label class="f">Usuario</label><input type="text" id="spuser" value="admin" autocapitalize="off"></div>
          <div class="grow"><label class="f">Contraseña</label><input type="password" id="sppass"></div>
        </div>
      </div>
      <div class="row" style="margin-top:8px">
        <div class="grow"><label class="f">Duración de cada medida</label>
          <select id="spsecs"><option value="5">5 s</option><option value="8" selected>8 s</option><option value="15">15 s</option><option value="30">30 s</option></select></div>
      </div>
      <button class="btn pri big" id="spbtn" style="margin-top:10px" onclick="toggleSpeed()">INICIAR TEST</button>
      <div id="sptool"></div>
    </div>
    <div class="card" id="spcard" hidden>
      <div class="spph" id="spphase">Listo</div>
      <div class="spnow"><b id="spnow">0</b><span>Mbps</span></div>
      <canvas id="spchart" width="700" height="300"></canvas>
      <div class="stats" id="spstats" style="margin-top:8px"></div>
      <div id="spverdict" style="margin-top:8px"></div>
    </div>
  </div>

  <div data-tool="ports" hidden>
    <div class="card">
      <div class="row">
        <div class="grow"><label class="f">Equipo</label><input type="text" id="pthost" class="mono" placeholder="192.168.1.64" inputmode="decimal"></div>
        <div style="width:140px"><label class="f">Puertos</label><select id="ptset"><option value="cctv">CCTV típicos</option><option value="1-1024">1–1024</option><option value="1-10000">1–10000</option><option value="custom">Otros…</option></select></div>
      </div>
      <input type="text" id="ptcustom" class="mono" placeholder="80,554,8000-8100" style="margin-top:8px" hidden>
      <button class="btn pri big" id="ptbtn" style="margin-top:10px" onclick="scanPorts()">ESCANEAR PUERTOS</button>
    </div>
    <div id="ptres"></div>
  </div>

  <div data-tool="rtsp" hidden>
    <div class="card">
      <h2>Probar vídeo RTSP</h2>
      <p class="small mute" style="margin:4px 0 10px">Comprueba de verdad que el stream existe y que la contraseña es correcta. Indica el códec (H.264/H.265).</p>
      <label class="f">URL</label><input type="text" id="rturl" class="mono" placeholder="rtsp://192.168.1.64:554/Streaming/Channels/101">
      <div class="chips" style="margin-top:8px" id="rtpl"></div>
      <div class="row" style="margin-top:8px">
        <div class="grow"><label class="f">Usuario</label><input type="text" id="rtuser" value="admin" autocapitalize="off"></div>
        <div class="grow"><label class="f">Contraseña</label><input type="password" id="rtpass"></div>
      </div>
      <div class="row" style="margin-top:10px">
        <button class="btn pri grow" onclick="testRtsp()">Probar stream</button>
        <button class="btn cy grow" onclick="openVLC(val('rturl'))">Abrir en VLC</button>
      </div>
    </div>
    <div id="rtres"></div>
  </div>

  <div data-tool="util" hidden>
    <div class="card" id="updcard">
      <div class="row"><h2 class="grow">PulsePing</h2><span class="mono small mute" id="updver"></span></div>
      <div class="tip" id="updmsg" style="margin-bottom:8px">Busca si hay una versión nueva. Necesita internet un momento (Wi‑Fi o datos).</div>
      <button class="btn cy" style="width:100%" id="updbtn" onclick="checkUpdate(true)">Buscar actualización</button>
    </div>
    <div class="card">
      <h2>Calculadora de subred</h2>
      <div class="row" style="margin-top:8px">
        <div class="grow"><label class="f">IP / prefijo</label><input type="text" id="scin" class="mono" value="192.168.1.64/24" oninput="calcSubnet()"></div>
      </div>
      <dl class="kv" id="scout" style="margin-top:10px"></dl>
    </div>
    <div class="card">
      <h2>¿Están en la misma red?</h2>
      <div class="row" style="margin-top:8px">
        <div class="grow"><label class="f">IP móvil/grabador</label><input type="text" id="sa" class="mono" value="192.168.1.50" oninput="sameNet()"></div>
        <div class="grow"><label class="f">IP cámara</label><input type="text" id="sb" class="mono" value="192.168.0.64" oninput="sameNet()"></div>
        <div style="width:76px"><label class="f">Prefijo</label><input type="number" id="sp" value="24" oninput="sameNet()"></div>
      </div>
      <div id="sameout" style="margin-top:10px"></div>
    </div>
    <div class="card">
      <h2>Fabricante por MAC</h2>
      <input type="text" id="macin" class="mono" placeholder="28:57:BE:12:34:56" style="margin-top:8px" oninput="macLookup()">
      <div id="macout" style="margin-top:8px" class="small"></div>
    </div>
    <div class="card">
      <h2>Colores RJ45</h2>
      <div class="seg" style="margin:8px 0" id="tseg"><button class="on" data-s="B">T568B (habitual)</button><button data-s="A">T568A</button></div>
      <div id="t568"></div>
      <p class="small mute" style="margin:10px 0 0">100 Mbps (cámaras) usa los pines 1‑2‑3‑6. Gigabit y PoE en modo B necesitan los 8. Si el enlace baja de 1000 a 100, sospecha de los pares azul o marrón.</p>
    </div>
  </div>

  <div data-tool="fab" hidden>
    <input type="text" id="fabq" placeholder="Buscar marca…" aria-label="Buscar marca" oninput="renderFab()" style="margin-bottom:8px">
    <div id="fablist"></div>
    <div class="tip">Valores de fábrica habituales. Cambian según modelo y firmware: confirma con el manual. Las cámaras modernas obligan a crear la contraseña al activarlas.</div>
  </div>

  <div data-tool="rep" hidden>
    <div class="card">
      <h2>Informe de puesta en marcha</h2>
      <div class="row" style="margin-top:8px">
        <div class="grow"><label class="f">Obra / cliente</label><input type="text" id="rpsite" oninput="saveMeta()"></div>
        <div class="grow"><label class="f">Técnico</label><input type="text" id="rptech" oninput="saveMeta()"></div>
      </div>
      <div class="row" style="margin-top:10px">
        <button class="btn pri grow" onclick="printReport()">Ver / PDF</button>
        <button class="btn grow" onclick="exportReportCSV()">CSV</button>
        <button class="btn" onclick="clearReport()">Borrar</button>
      </div>
    </div>
    <div id="rplist"></div>
  </div>
</section>
</main>

<nav id="nav">
  <button class="on" data-tab="scan"><svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2"><circle cx="5" cy="6" r="2"/><circle cx="12" cy="6" r="2"/><circle cx="19" cy="6" r="2"/><circle cx="5" cy="13" r="2"/><circle cx="12" cy="13" r="2" fill="currentColor"/><circle cx="19" cy="13" r="2"/><circle cx="5" cy="20" r="2" fill="currentColor"/><circle cx="12" cy="20" r="2"/><circle cx="19" cy="20" r="2"/></svg>PulsePing</button>
  <button data-tab="cams"><svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2"><rect x="2" y="7" width="14" height="10" rx="2"/><path d="M16 11l6-3v8l-6-3"/></svg>Cámaras</button>
  <button data-tab="view"><svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2"><rect x="3" y="3" width="8" height="8" rx="1.5"/><rect x="13" y="3" width="8" height="8" rx="1.5"/><rect x="3" y="13" width="8" height="8" rx="1.5"/><rect x="13" y="13" width="8" height="8" rx="1.5"/></svg>Visor</button>
  <button data-tab="comm"><svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2"><path d="M9 11l3 3 8-8"/><path d="M20 12v7a2 2 0 0 1-2 2H6a2 2 0 0 1-2-2V5a2 2 0 0 1 2-2h9"/></svg>Alta</button>
  <button data-tab="tools"><svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2"><path d="M3 12h4l3-7 4 14 3-7h4"/></svg>Pruebas</button>
</nav>

<div id="shade" onclick="closeSheet()"></div>
<div id="sheet"><div class="grab"></div><div id="sheetbody"></div></div>
<div id="toast"></div>

<script>
"use strict";
const $ = s => document.querySelector(s);
const $$ = s => [...document.querySelectorAll(s)];
const val = id => document.getElementById(id).value.trim();
const esc = s => String(s ?? "").replace(/[&<>"']/g, c => ({"&":"&amp;","<":"&lt;",">":"&gt;",'"':"&quot;","'":"&#39;"}[c]));
const DEMO = !!window.__PULSEPING_DEMO__ || location.protocol === "file:" || /[?&]demo/.test(location.search);
const LS = { get:(k,d)=>{try{const v=localStorage.getItem("pp_"+k);return v===null?d:JSON.parse(v)}catch(e){return d}},
             set:(k,v)=>{try{localStorage.setItem("pp_"+k,JSON.stringify(v))}catch(e){}} };

async function api(path, body){
  if (DEMO) return Mock.call(path, body);
  const opt = body === undefined ? {} : {method:"POST", headers:{"Content-Type":"application/json"}, body:JSON.stringify(body)};
  const r = await fetch(path, opt);
  const j = await r.json().catch(()=>({error:"Respuesta no válida"}));
  if (!r.ok) throw new Error(j.error || ("HTTP " + r.status));
  return j;
}
function toast(t){ const e=$("#toast"); e.textContent=t; e.classList.add("on"); clearTimeout(e._t); e._t=setTimeout(()=>e.classList.remove("on"),2400); }
function openSheet(html){ $("#sheetbody").innerHTML=html; $("#shade").style.display="block"; requestAnimationFrame(()=>$("#sheet").classList.add("on")); }
function closeSheet(){ $("#sheet").classList.remove("on"); setTimeout(()=>$("#shade").style.display="none",200); }
function copy(t){ (navigator.clipboard?navigator.clipboard.writeText(t):Promise.reject()).then(()=>toast("Copiado"),()=>{prompt("Copia:",t)}); }
function busy(btn, on, txt){ if(on){btn._t=btn.innerHTML;btn.innerHTML='<span class="spin"></span>'+(txt||"");btn.disabled=true}else{btn.innerHTML=btn._t||btn.innerHTML;btn.disabled=false} }
function fmtT(t){ const d=new Date(t*1000); return d.toLocaleTimeString("es-ES",{hour12:false}); }
function fmtD(t){ const d=new Date(t*1000); return d.toLocaleString("es-ES",{hour12:false}); }
function ipNum(ip){ return ip.split(".").reduce((a,b)=>a*256+(+b),0); }
function openVLC(url){ if(!url){toast("Falta la URL");return;}
  const m = url.match(/^rtsp:\/\/(.*)$/i); if(!m){location.href=url;return;}
  location.href = "intent://"+m[1]+"#Intent;scheme=rtsp;package=org.videolan.vlc;S.browser_fallback_url="+encodeURIComponent("https://play.google.com/store/apps/details?id=org.videolan.vlc")+";end"; }
function withCreds(url,u,p){ if(!u) return url; return url.replace(/^rtsp:\/\//i,"rtsp://"+encodeURIComponent(u)+(p?":"+encodeURIComponent(p):"")+"@"); }

/* ---------------- navegación ---------------- */
let curTab = "scan";
$$("#nav button").forEach(b=>b.onclick=()=>showTab(b.dataset.tab));
function showTab(t){
  curTab=t; $$("#nav button").forEach(b=>b.classList.toggle("on",b.dataset.tab===t));
  $$("section.tab").forEach(s=>s.classList.toggle("on",s.id==="t-"+t)); window.scrollTo(0,0);
  if(t==="diag") pollLink(); if(t==="tools" && curTool==="rep") renderReport(); viewActive(t==="view");
}
let curTool="ping";
$$("#toolseg button").forEach(b=>b.onclick=()=>{ curTool=b.dataset.t; $$("#toolseg button").forEach(x=>x.classList.toggle("on",x===b));
  $$("[data-tool]").forEach(d=>d.hidden=d.dataset.tool!==curTool); if(curTool==="rep") renderReport(); if(curTool==="util"){calcSubnet();sameNet();} if(curTool==="speed") spKind(SPK); if(curTool==="fab") renderFab(); });

/* ---------------- enlace ---------------- */
let INFO=null;
function netIf(){ if(!INFO) return null; const e=INFO.eth; return (e&&e.ip&&e.carrier!==false)? e : (INFO.work||e); }
async function refreshInfo(){
  try{ INFO = await api("/api/info"); }catch(e){ $("#linktxt").textContent="Servidor no disponible"; $("#linkdot").className="dot bad"; return; }
  const e=INFO.eth;
  let cls="bad", txt="Sin adaptador Ethernet";
  if(e){ if(e.carrier===false){txt="Sin enlace ("+e.name+")";}
    else{ cls = e.ip ? "ok":"warn"; txt=(e.speed? e.speed+" Mbps · ":"")+(e.ip? e.ip+"/"+e.prefix : "sin IP"); } }
  if(INFO.others_active && INFO.others_active.length && cls==="ok") cls="warn";
  const w=INFO.work; if(cls!=="ok" && w && w.ip && w.kind==="wifi"){ cls="warn"; txt="Wi‑Fi · "+w.ip+"/"+w.prefix; }
  $("#linkdot").className="dot "+cls; $("#linktxt").textContent=txt;
  if(!LS.get("pref_set",false) && e && e.ip){ const p=e.ip.split(".").slice(0,3).join(".")+"."; if($("#pref").value==="192.168.1." && p!=="192.168.1.") {} }
  renderPresets();
}
function showLink(){
  const e=INFO&&INFO.eth;
  let h='<h2>Conexión Ethernet</h2>';
  if(!e){ h+='<p class="mute">No se detecta el adaptador USB‑C a RJ45. Conéctalo y espera unos segundos.</p>'; }
  else{
    h+='<dl class="kv" style="margin-top:10px">'+
      kv("Interfaz",e.name)+kv("Enlace",e.carrier===false?"NO":"Sí")+kv("Velocidad",e.speed?e.speed+" Mbps":"n/d")+kv("Dúplex",e.duplex||"n/d")+
      kv("IP",e.ip?e.ip+"/"+e.prefix:"—")+kv("Máscara",e.mask||"—")+kv("Puerta enlace",e.gateway||"—")+kv("MAC",e.mac||"n/d")+
      kv("Caídas enlace",e.carrier_changes??"n/d")+kv("Errores CRC",e.rx_crc_errors??"n/d")+'</dl>';
  }
  if(INFO && INFO.others_active && INFO.others_active.length)
    h+='<div class="warnbox" style="margin-top:12px">Activos: '+INFO.others_active.map(i=>esc(i.name+" ("+i.ip+")")).join(", ")+'. Desactiva Wi‑Fi y datos móviles para que todo vaya por el cable.</div>';
  if(e && !e.ip) h+='<div class="warnbox" style="margin-top:12px">Sin IP: la red no tiene DHCP. En Samsung: Ajustes → Conexiones → Más ajustes de conexión → Ethernet → IP estática. Pon una IP libre de la red de las cámaras (p. ej. 192.168.1.250).</div>';
  h+='<p class="small mute" style="margin-top:10px">Ping por: '+esc(INFO?INFO.icmp:"")+' · PulsePing '+esc(INFO?INFO.version:"")+'</p>';
  h+='<div class="acts"><button class="btn pri" onclick="netSheet()">Tarjeta de red / IP</button><button class="btn" onclick="closeSheet()">Cerrar</button></div>';
  openSheet(h);
}
const ist=(i,c,v,l)=>'<div><span class="ii '+c+'">'+i+'</span><b>'+esc(v)+'</b><span>'+esc(l)+'</span></div>';
const kv=(k,v)=>'<dt>'+esc(k)+'</dt><dd>'+esc(v)+'</dd>';

/* ---------------- PulsePing ---------------- */
const BASE_PRESETS = [
  {n:"Red del móvil", auto:true},
  {n:"192.168.1.x · Hikvision/Dahua fábrica", p:"192.168.1.", a:1, b:254},
  {n:"192.168.0.x · routers / Axis", p:"192.168.0.", a:1, b:254},
  {n:"192.168.254.x · NVR Hikvision PoE", p:"192.168.254.", a:1, b:254},
  {n:"10.1.1.x · NVR Dahua PoE", p:"10.1.1.", a:1, b:254},
  {n:"192.0.0.x · Hikvision antigua", p:"192.0.0.", a:1, b:254},
  {n:"192.168.2.x", p:"192.168.2.", a:1, b:254},
  {n:"192.168.10.x", p:"192.168.10.", a:1, b:254},
  {n:"192.168.100.x", p:"192.168.100.", a:1, b:254},
  {n:"192.168.8.x", p:"192.168.8.", a:1, b:254},
  {n:"10.0.0.x", p:"10.0.0.", a:1, b:254},
  {n:"172.16.0.x", p:"172.16.0.", a:1, b:254},
];
function presetList(){
  const out=[];
  for(const p of BASE_PRESETS){
    if(p.auto){ const e=netIf(); if(e&&e.ip){ out.push({n:"Mi red · "+e.ip.split(".").slice(0,3).join(".")+".x", p:e.ip.split(".").slice(0,3).join(".")+".", a:1, b:254, mine:true}); } }
    else out.push(p);
  }
  return out.concat(LS.get("presets",[]).map(x=>Object.assign({user:true},x)));
}
function renderPresets(){
  const cur=val("pref")+"|"+val("from")+"|"+val("to");
  const L=presetList(); const sel=L.find(p=>(p.p+"|"+p.a+"|"+p.b)===cur);
  $("#ddlbl").textContent = sel ? sel.n : "Rangos típicos";
  $("#presets").innerHTML = L.map((p,i)=>'<div class="ddi'+(p===sel?" on":"")+'" role="option" data-i="'+i+'"><span class="grow">'+esc(p.n)+'</span><span class="mono small mute">'+esc(p.p)+p.a+'–'+p.b+'</span>'+(p.user?'<button class="ddx" data-x="'+i+'" aria-label="Borrar">✕</button>':'')+'</div>').join("")+
    '<div class="ddi add" onclick="savePreset()">+ Guardar el rango actual</div>';
  $$("#presets .ddi[data-i]").forEach(c=>c.onclick=(ev)=>{ const p=presetList()[+c.dataset.i];
    if(ev.target.dataset.x!==undefined){ ev.stopPropagation(); if(confirm("¿Borrar el rango «"+p.n+"»?")){ LS.set("presets",LS.get("presets",[]).filter(x=>x.n!==p.n)); renderPresets(); } return; }
    $("#pref").value=p.p; $("#from").value=p.a; $("#to").value=p.b; LS.set("last",{p:p.p,a:p.a,b:p.b}); closeDD(); renderPresets(); });
}
function toggleDD(){ const l=$("#presets"); if(l.hidden){ l.hidden=false; $("#dd").classList.add("open"); $("#ddbtn").setAttribute("aria-expanded","true"); } else closeDD(); }
function closeDD(){ $("#presets").hidden=true; $("#dd").classList.remove("open"); $("#ddbtn").setAttribute("aria-expanded","false"); }
document.addEventListener("click",ev=>{ const d=document.getElementById("dd"); if(d && !d.contains(ev.target)) closeDD(); });
function savePreset(){
  closeDD();
  const p=normPref(val("pref")), a=+val("from"), b=+val("to");
  const n=prompt("Nombre del rango", p+a+"-"+b); if(!n) return;
  const l=LS.get("presets",[]).filter(x=>x.n!==n); l.push({n,p,a,b}); LS.set("presets",l); renderPresets(); toast("Rango guardado");
}
function normPref(p){ p=p.trim().replace(/\s/g,""); const parts=p.split(".").filter(x=>x!==""); return parts.slice(0,3).join(".")+"."; }
["pref","from","to"].forEach(id=>document.getElementById(id).addEventListener("change",()=>{LS.set("last",{p:val("pref"),a:+val("from"),b:+val("to")});renderPresets();}));

let SCAN=null, scanTimer=null, page=0, filter="all", prevUp={};
$$("#flt button").forEach(b=>b.onclick=()=>{filter=b.dataset.f; $$("#flt button").forEach(x=>x.classList.toggle("on",x===b)); page=0; renderGrid();});
async function togglePulse(){
  if(SCAN && SCAN.running){ await api("/api/scan/stop",{}); toast("Detenido"); pollScan(); return; }
  const pref=normPref(val("pref")); let a=parseInt(val("from")), b=parseInt(val("to"));
  if(!/^\d{1,3}\.\d{1,3}\.\d{1,3}\.$/.test(pref) || pref.split(".").slice(0,3).some(x=>+x>255)){ toast("Prefijo no válido. Ejemplo: 192.168.1."); return; }
  if(isNaN(a)||isNaN(b)||a<0||b>255||a>255||b<0){ toast("Rango 0–255"); return; }
  if(a>b) [a,b]=[b,a];
  $("#pref").value=pref; LS.set("last",{p:pref,a,b});
  checkRangeNet(pref);
  try{
    await api("/api/scan/start",{range:pref+a+"-"+b, continuous:$("#cont").checked, interval:Math.min(3600,Math.max(1,parseInt($("#ival").value)||2)), timeout:1.0, ports:true});
    LS.set("ival",+$("#ival").value);
    page=0; prevUp={}; pollScan();
  }catch(e){ toast(e.message); }
}
async function pollScan(){
  clearTimeout(scanTimer);
  try{ SCAN = await api("/api/scan"); }catch(e){ scanTimer=setTimeout(pollScan,3000); return; }
  renderGrid(); renderEvents();
  const run=SCAN.running;
  $("#t-scan").classList.toggle("running", !!run); if(!run) $("#t-scan").classList.remove("editing");
  if(run && SCAN.cfg && SCAN.cfg.spec) $("#runtxt").textContent = SCAN.cfg.spec.replace(/(\d+)-(\d+)$/,"$1–$2")+(SCAN.cfg.continuous?" · cada "+SCAN.cfg.interval+" s":"");
  const b=$("#pulsebtn"); b.textContent = run ? "DETENER" : "PULSE"; b.className="btn "+(run?"stop":"pri");
  if(run) scanTimer=setTimeout(pollScan, 1000);
}
function editScan(){ $("#t-scan").classList.toggle("editing"); }
function visibleHosts(){
  if(!SCAN) return [];
  return SCAN.hosts.filter(h=> filter==="all" || (filter==="up"?h.up===true:h.up===false));
}
function renderGrid(){
  if(!SCAN || !SCAN.hosts.length){ $("#grid").innerHTML='<div class="empty" style="grid-column:1/-1">Pon el rango y pulsa <b>PULSE</b>.</div>'; $("#pages").innerHTML=""; return; }
  const on=SCAN.hosts.filter(h=>h.up).length, off=SCAN.hosts.filter(h=>h.up===false).length;
  $("#nOn").textContent=on; $("#nOff").textContent=off;
  $("#cyc").textContent = SCAN.cycle ? ("⟳ "+SCAN.cycle) : (SCAN.running?"probando…":"");
  const hs=visibleHosts(), per=30, np=Math.max(1,Math.ceil(hs.length/per)); if(page>=np) page=np-1;
  let ph="";
  for(let i=0;i<np;i++){ const sl=hs.slice(i*per,(i+1)*per); if(!sl.length) break;
    const o=sl.filter(h=>h.up).length;
    ph+='<span class="pg'+(i===page?" on":"")+'" data-p="'+i+'">.'+sl[0].ip.split(".")[3]+'–.'+sl[sl.length-1].ip.split(".")[3]+(o?'<small>'+o+'</small>':'')+'</span>'; }
  $("#pages").innerHTML = np>1?ph:"";
  $$("#pages .pg").forEach(p=>p.onclick=()=>{page=+p.dataset.p;renderGrid();});
  const sl=hs.slice(page*per,(page+1)*per);
  if(!sl.length){ $("#grid").innerHTML='<div class="empty" style="grid-column:1/-1">Ninguna IP '+(filter==="up"?"online":"offline")+'.</div>'; return; }
  $("#grid").innerHTML = sl.map(h=>{
    const cls = h.up===true?"up":(h.up===false?"down":"");
    const pulse = h.up===true && SCAN.cycle!==prevUp[h.ip] ? " pulse":"";
    const tag = h.name || h.vendor || "";
    const st = h.sent ? (h.up ? '<span class="k">✔'+h.ok_row+'</span><span class="x">✖'+(h.sent-h.recv)+'</span>' : '<span class="x">✖'+h.fails_row+'</span>'+(h.recv?'<span class="k">✔'+h.recv+'</span>':'')) : '';
    return '<div class="led '+cls+(h.changes>0&&h.recv>0?" flap":"")+pulse+'" data-ip="'+h.ip+'"><span class="top"><span class="lamp"></span><span class="oct">.'+h.ip.split(".")[3]+'</span></span>'+
      '<span class="ms">'+(h.up&&h.rtt!=null?(h.rtt<1?"<1":Math.round(h.rtt))+" ms":(h.up===false&&h.recv>0?"caída":""))+'</span><span class="st">'+st+'</span>'+(tag?'<span class="tag">'+esc(tag)+'</span>':'')+'</div>';
  }).join("");
  sl.forEach(h=>{ if(h.up) prevUp[h.ip]=SCAN.cycle; });
  $$("#grid .led").forEach(d=>d.onclick=()=>hostSheet(d.dataset.ip));
}
function renderEvents(){
  const ev=(SCAN&&SCAN.events)||[];
  $("#evcard").hidden=!ev.length; if(!ev.length) return;
  $("#events").innerHTML = ev.slice(-60).reverse().map(e=>'<div class="ev"><span class="mono mute">'+fmtT(e.t)+'</span><span class="mono">'+esc(e.ip)+'</span>'+
    (e.ev==="down"?'<span style="color:#7fb7ff">▼ caída</span>':'<span class="on-c">▲ vuelve</span>')+'<span class="mute">'+esc(e.name)+'</span></div>').join("");
}
function hostSheet(ip){
  const h=SCAN.hosts.find(x=>x.ip===ip); if(!h) return;
  const st = h.up?'<span class="badge o">ONLINE</span>':(h.up===false?'<span class="badge c">OFFLINE</span>':'<span class="badge">sin probar</span>');
  const ports=(h.ports||[]);
  let links='';
  const webp = ports.find(p=>[80,8080].includes(p)), sp = ports.includes(443);
  let html='<div class="row"><h2 class="mono grow">'+esc(ip)+'</h2>'+st+'</div>'+
    (h.name?'<div style="margin-top:2px">'+esc(h.name)+'</div>':'')+
    '<div class="ist">'+
      ist("✔","k",h.ok_row||0,"OK seguidos")+ist("✖","x",h.fails_row||0,"fallos seguidos")+ist("⟳","",h.sent||0,"enviados")+
      ist("✔","k",h.recv||0,"OK total")+ist("✖","x",(h.sent||0)-(h.recv||0),"fallos total")+ist("%","x",h.loss!=null?h.loss:"—","pérdida")+
      ist("⏱","",h.rtt!=null?h.rtt:"—","ms último")+ist("≈","",h.avg!=null?h.avg:"—","ms media")+ist("▲","",h.max!=null?h.max:"—","ms máx")+
      ist("⚡","r",h.changes||0,"caídas")+ist("⛓","r",h.max_fail_row||0,"peor racha ✖")+ist("◷","",h.last_up?fmtT(h.last_up):"—","última OK")+'</div>'+
    '<dl class="kv" style="margin-top:10px">'+
    kv("Última vez online",h.last_up?fmtT(h.last_up):"—")+kv("MAC",h.mac||"—")+kv("Fabricante",h.vendor||"—")+
    kv("Puertos",ports.length?ports.join(", "):(h.ports?"ninguno típico":"—"))+'</dl>'+
    '<div class="acts">'+
    '<a class="btn pri" href="http://'+ip+(webp&&webp!==80?":"+webp:"")+'" target="_blank" rel="noopener">Abrir web</a>'+
    (sp?'<a class="btn" href="https://'+ip+'" target="_blank" rel="noopener">Abrir HTTPS</a>':'<a class="btn" href="https://'+ip+'" target="_blank" rel="noopener">HTTPS</a>')+
    '<button class="btn cy" onclick="goCommission(\''+ip+'\')">Puesta en marcha</button>'+
    '<button class="btn" onclick="goPing(\''+ip+'\')">Ping continuo</button>'+
    '<button class="btn" onclick="goPorts(\''+ip+'\')">Puertos</button>'+
    '<button class="btn" onclick="copy(\''+ip+'\')">Copiar IP</button></div>';
  openSheet(html);
}
function goCommission(ip){ closeSheet(); showTab("comm"); $("#cmip").value=ip; const d=CAMS.find(c=>c.ip===ip); if(d&&!val("cmname")) $("#cmname").value=d.name||""; }
function goPing(ip){ closeSheet(); showTab("tools"); selTool("ping"); $("#pghost").value=ip; }
function goPorts(ip){ closeSheet(); showTab("tools"); selTool("ports"); $("#pthost").value=ip; scanPorts(); }
function goDiag(ip){ closeSheet(); showTab("diag"); $("#dgip").value=ip; }
function selTool(t){ $$("#toolseg button").find(b=>b.dataset.t===t).click(); }
function exportCSV(){
  if(!SCAN||!SCAN.hosts.length){toast("Nada que exportar");return;}
  const rows=[["IP","Estado","Ping ms","Min","Media","Max","Enviados","Recibidos","Perdida %","Caidas","MAC","Fabricante","Modelo","Puertos"]];
  SCAN.hosts.forEach(h=>rows.push([h.ip,h.up?"online":(h.up===false?"offline":""),h.rtt??"",h.min??"",h.avg??"",h.max??"",h.sent,h.recv,h.loss??"",h.changes,h.mac,h.vendor,h.name,(h.ports||[]).join(" ")]));
  rows.push([]); rows.push(["Registro de caidas"]); (SCAN.events||[]).forEach(e=>rows.push([fmtD(e.t),e.ip,e.ev==="down"?"caida":"vuelve",e.name]));
  download("pulseping_"+stamp()+".csv", rows.map(r=>r.map(c=>'"'+String(c??"").replace(/"/g,'""')+'"').join(";")).join("\r\n"));
}
function stamp(){ const d=new Date(), z=n=>String(n).padStart(2,"0"); return d.getFullYear()+z(d.getMonth()+1)+z(d.getDate())+"_"+z(d.getHours())+z(d.getMinutes()); }
function download(name, text, type){ const b=new Blob(["\ufeff"+text],{type:type||"text/csv;charset=utf-8"}); const a=document.createElement("a"); a.href=URL.createObjectURL(b); a.download=name; document.body.appendChild(a); a.click(); setTimeout(()=>{URL.revokeObjectURL(a.href);a.remove();},500); }

/* ---------------- Cámaras ---------------- */
let CAMS=[], CAMR=null, camF="all";
$$("#camflt button").forEach(b=>b.onclick=()=>{camF=b.dataset.f; $$("#camflt button").forEach(x=>x.classList.toggle("on",x===b)); renderCams(CAMR);});
async function discoverCams(){
  const b=$("#discbtn"); busy(b,true," Buscando…");
  try{
    const r=await api("/api/discover?wait=4");
    CAMS=r.devices||[]; CAMR=r; renderCams(r);
  }catch(e){ toast(e.message); }
  busy(b,false);
}
async function deepSweep(){
  const b=$("#deepbtn"); busy(b,true," Barriendo redes típicas…");
  try{
    const r=await api("/api/deepsweep",{});
    if(!r.ok){ openSheet('<h2>Barrido profundo</h2><div class="warnbox" style="margin-top:10px">'+esc(r.error)+'.<br>Sin root, la búsqueda normal ya encuentra las cámaras con SADP, Dahua, XMeye, ONVIF, UPnP o IPv6 activos, que son casi todas. El barrido profundo solo hace falta para equipos que tienen todo eso desactivado.</div><button class="btn" style="width:100%;margin-top:8px" onclick="closeSheet()">Cerrar</button>'); }
    else openSheet('<h2>Barrido profundo</h2><p class="small mute">'+r.scanned+' redes típicas · '+r.found.length+' equipos responden a ping</p><div class="list">'+
      (r.found.length?r.found.map(f=>'<div class="row"><b class="mono grow">'+esc(f.ip)+'</b><span class="small">'+esc([f.vendor,f.model].filter(Boolean).join(" · ")||f.mac||"")+'</span><button class="btn sm" onclick="netSheet(\''+esc(f.ip.split(".").slice(0,3).join(".")+".")+'\')">Entrar</button></div>').join(""):'<div class="mute">Nada</div>')+
      '</div><button class="btn" style="width:100%;margin-top:8px" onclick="closeSheet()">Cerrar</button>');
  }catch(e){ toast(e.message); }
  busy(b,false);
}
function devType(c){
  const t=((c.model||"")+" "+(c.name||"")+" "+(c.server||"")).toUpperCase();
  if(/NVR|DVR|XVR|HVR|RECORDER|GRABADOR|DS-7|DS-9|DHI-NVR|IVSS/.test(t)) return "Grabador";
  if(/ROUTER|GATEWAY|SWITCH|AP\b|ACCESS POINT|TP-LINK|NETGEAR|UBIQUITI|MIKROTIK|FRITZ|LIVEBOX|HGU|ONT/.test(t)) return "Red";
  if(/PRINTER|IMPRES/.test(t)) return "Impresora";
  if(/TV|CHROMECAST|ROKU|SONOS/.test(t)) return "Multimedia";
  if((c.source||[]).some(x=>/SADP|Dahua|ONVIF|XMeye|RTSP/i.test(x))||/IPC|CAM|DS-2C|DH-IPC|IPC-/.test(t)) return "Cámara";
  return "Equipo";
}
function renderCams(r){
  if(!r) return;
  if(!CAMS.length){ $("#camlist").innerHTML='<div class="card empty">No ha respondido ningún equipo.<br>Comprueba el enlace (arriba) y que el móvil esté en el mismo switch/VLAN que las cámaras.'+(r&&r.errors&&r.errors.length?'<br><span class="small">'+esc(r.errors.join(" · "))+'</span>':'')+'</div>'; return; }
  const dups=CAMS.filter(c=>c.dup_ip).length;
  let h='<div class="card"><div class="row"><span class="grow">Mi red: <b class="mono">'+esc(r.my_net||"sin IP")+'</b></span><span class="small mute">'+CAMS.length+' equipos</span></div>';
  if(r.other_nets&&r.other_nets.length){
    h+='<div class="chips onets" style="margin-top:6px;flex-wrap:wrap;align-items:center"><span class="small mute">Otras redes:</span>'+
      r.other_nets.map(n=>{const pr=n.split("/")[0].split(".").slice(0,3).join(".")+".";return '<span class="chip on" onclick="netSheet(\''+esc(pr)+'\')">'+esc(n)+' →</span>';}).join("")+'</div>';
  }
  if(dups) h+='<div class="small" style="margin-top:8px;color:var(--red)">Hay IP duplicadas.</div>';
  h+='</div>';
  const list=CAMS.map((c,i)=>[c,i]).filter(([c])=>camF==="all"||(camF==="other"?c.same_subnet===false:(c.dup_ip||c.activated===false||c.same_subnet===false||c.factory_ip)));
  if(!list.length) h+='<div class="card empty">Ningún equipo en este filtro.</div>';
  if(list.length) h+='<div class="card dlist">'+list.map(([c,i])=>{
    const badges=[];
    (c.source||[]).forEach(s=>badges.push('<span class="badge">'+esc(s)+'</span>'));
    if(c.dup_ip) badges.push('<span class="badge r">IP DUPLICADA</span>');
    if(c.same_subnet===false) badges.push('<span class="badge o">OTRA SUBRED</span>');
    if(c.factory_ip) badges.push('<span class="badge o">IP DE FÁBRICA</span>');
    if(c.activated===false) badges.push('<span class="badge r">SIN ACTIVAR</span>');
    if(c.activated===true) badges.push('<span class="badge c">Activada</span>');
    if(c.dhcp) badges.push('<span class="badge">DHCP</span>');
    if(!c.ip) badges.push('<span class="badge o">IPv4 DESCONOCIDA</span>');
    const bad=c.dup_ip||c.activated===false, warn=c.same_subnet===false||c.factory_ip||!c.ip;
    const nm=[c.vendor,c.model||c.name].filter(Boolean).join(" · ")||"Dispositivo";
    const ty=c.activated===false?'<span class="ty r">Inactiva</span>':'<span class="ty">'+devType(c)+'</span>';
    return '<div class="dl" id="dl'+i+'"><div class="dlh" onclick="this.parentNode.classList.toggle(\'open\')"><span class="dot '+(bad?"bad":warn?"warn":"ok")+'"></span><span class="ip">'+esc(c.ip||"sin IPv4")+'</span><span class="nm">'+esc(nm)+'</span>'+ty+'<span class="chev">›</span></div><div class="dlb">'+
      '<div>'+badges.join("")+'</div>'+
      '<dl class="kv" style="margin-top:8px">'+(c.vendor?kv("Marca",c.vendor):"")+(c.name&&c.model?kv("Nombre",c.name):"")+(c.mac?kv("MAC",c.mac):"")+(c.serial?kv("Serie",c.serial):"")+
      (c.fw?kv("Firmware",c.fw):"")+(c.mask?kv("Máscara",c.mask):"")+(c.gateway?kv("Puerta enlace",c.gateway):"")+(c.http_port?kv("Puerto web",c.http_port):"")+
      (c.channels?kv("Canales",c.channels):"")+(c.ipv6?kv("IPv6",c.ipv6):"")+'</dl>'+
      (c.server?'<div class="small mute" style="margin-top:4px">'+esc(c.server)+'</div>':'')+
      (!c.ip?'<div class="warnbox" style="margin:10px 0 0">Equipo conectado (detectado por IPv6) que no responde a ninguna búsqueda IPv4. Por la MAC es <b>'+esc(c.vendor||"desconocido")+'</b>. Prueba el barrido profundo o PulsePing en sus redes de fábrica.</div>':'')+
      (c.same_subnet===false?'<div class="warnbox" style="margin:10px 0 0">Está en otra red ('+esc(c.net||c.ip)+'). Pon una IP de su red en el móvil para abrirla y configurarla.<button class="btn sm pri" style="margin-top:8px;width:100%" onclick="netSheet(\''+esc(c.ip.split(".").slice(0,3).join(".")+".")+'\')">Entrar en su red ('+esc(c.ip.split(".").slice(0,3).join("."))+'.250)</button></div>':'')+
      '<div class="dacts">'+(c.ip&&c.same_subnet!==false?'<a class="btn pri sm" href="http://'+esc(c.ip)+(c.http_port&&c.http_port!=="80"?":"+esc(c.http_port):"")+'" target="_blank" rel="noopener">Web</a>':'')+
      (c.ip?'<button class="btn cy sm" onclick="goCommission(\''+esc(c.ip)+'\')">Alta</button>':'')+
      (c.ip&&c.same_subnet!==false?'<button class="btn cy sm" onclick="goView(\''+esc(c.ip)+'\')">Vídeo</button>':'')+
      (c.ip?'<button class="btn sm" onclick="getStreams('+i+',this)">RTSP</button>':'')+
      (c.ip?'<button class="btn sm" onclick="goPing(\''+esc(c.ip)+'\')">Ping</button>':'')+'</div><div id="st'+i+'"></div></div></div>';
  }).join("")+'</div>';
  $("#camlist").innerHTML=h;
}
async function getStreams(i,btn){
  const c=CAMS[i]; busy(btn,true);
  try{
    const r=await api("/api/onvif/streams",{ip:c.ip,user:val("cuser"),pass:$("#cpass").value,url:c.onvif_url});
    let h='';
    if(!r.ok){ h='<div class="warnbox" style="margin-top:10px">'+esc(r.error||"Error")+'</div>'; }
    else h='<div class="list" style="margin-top:10px">'+r.streams.map(s=>'<div><div class="row"><b class="grow">'+esc(s.name||s.token)+'</b><span class="small mute">'+esc([s.enc,s.res].filter(Boolean).join(" · "))+'</span></div>'+
      '<div class="mono small" style="word-break:break-all;margin:4px 0">'+esc(s.uri)+'</div><div class="row"><button class="btn sm" onclick="copy(\''+esc(s.uri)+'\')">Copiar</button>'+
      '<button class="btn sm cy" onclick="openVLC(withCreds(\''+esc(s.uri)+'\',val(\'cuser\'),document.getElementById(\'cpass\').value))">VLC</button></div></div>').join("")+'</div>';
    document.getElementById("st"+i).innerHTML=h;
  }catch(e){ toast(e.message); }
  busy(btn,false);
}

/* ---------------- Puesta en marcha ---------------- */
const ICON={ok:"✓",warn:"!",fail:"✕",skip:"–"};
const VTXT={ok:"CÁMARA OK",warn:"OK CON AVISOS",fail:"FALLOS A CORREGIR"};
function checksHTML(list){ return list.map(c=>'<div class="ck"><span class="ic '+c.status+'">'+ICON[c.status]+'</span><div><b>'+esc(c.name)+'</b><div class="small">'+esc(c.detail)+'</div>'+(c.fix?'<div class="fix">→ '+esc(c.fix)+'</div>':'')+'</div></div>').join(""); }
let LASTCOMM=null;
async function runCommission(){
  const ip=val("cmip"); if(!ip){toast("Pon la IP de la cámara");return;}
  const b=$("#cmbtn"); busy(b,true," Probando (≈10 s)…");
  $("#cmres").innerHTML="";
  try{
    const r=await api("/api/commission",{ip,user:val("cmuser"),pass:$("#cmpass").value,stream:val("cmrtsp"),count:30});
    r.name=val("cmname"); LASTCOMM=r;
    $("#cmres").innerHTML='<div class="card"><div class="verdict '+r.result+'">'+VTXT[r.result]+'</div>'+
      '<div class="small mute" style="text-align:center;margin-bottom:6px">'+esc(r.ip)+' · '+r.secs+' s</div>'+checksHTML(r.checks)+
      '<div class="acts"><button class="btn pri" onclick="saveComm()">Guardar en informe</button><a class="btn" href="http://'+esc(r.ip)+'" target="_blank" rel="noopener">Abrir web</a>'+
      ((r.streams||[]).find(s=>s.ok)?'<button class="btn cy" onclick="openVLC(withCreds(\''+esc(r.streams.find(s=>s.ok).url)+'\',val(\'cmuser\'),document.getElementById(\'cmpass\').value))">Ver en VLC</button>':'')+
      '<button class="btn" onclick="runCommission()">Repetir</button></div></div>';
  }catch(e){ toast(e.message); }
  busy(b,false);
}
function saveComm(){
  if(!LASTCOMM) return;
  const l=LS.get("report",[]); const r=LASTCOMM;
  const dev=r.device||{}, ok=(r.streams||[]).find(s=>s.ok);
  const g=id=>(r.checks.find(c=>c.id===id)||{}).detail||"";
  l.push({t:r.time, name:r.name||"", ip:r.ip, result:r.result, model:dev.model||((r.onvif||{}).info||{}).model||"", mac:dev.mac||"", serial:dev.serial||((r.onvif||{}).info||{}).serialnumber||"",
          fw:dev.fw||((r.onvif||{}).info||{}).firmwareversion||"", link:g("link"), ping:g("ping"), stream:ok?(ok.codec||"OK"):g("stream"), rtsp:ok?ok.url:"",
          checks:r.checks.map(c=>({n:c.name,s:c.status,d:c.detail}))});
  LS.set("report",l); toast("Guardado en el informe ("+l.length+")");
  $("#cmname").value=""; 
}

/* ---------------- Averías ---------------- */
async function runDiagnose(){
  const b=$("#dgbtn"); busy(b,true," Diagnosticando…"); $("#dgres").innerHTML="";
  try{
    const r=await api("/api/diagnose",{ip:val("dgip")});
    const order={fail:0,warn:1,ok:2}; const worst=r.steps.reduce((a,c)=>order[c.status]<order[a]?c.status:a,"ok");
    const first=r.steps.find(s=>s.status==="fail")||r.steps.find(s=>s.status==="warn");
    $("#dgres").innerHTML='<div class="card"><div class="verdict '+worst+'">'+(worst==="ok"?"TODO CORRECTO":(first?esc(first.name):"Revisar"))+'</div>'+
      (first&&first.fix?'<div class="small" style="text-align:center;margin-bottom:8px">'+esc(first.fix)+'</div>':'')+checksHTML(r.steps)+'</div>';
  }catch(e){ toast(e.message); }
  busy(b,false);
}
let linkTimer=null, link0=null;
async function pollLink(){
  clearTimeout(linkTimer);
  if(curTab!=="diag") return;
  try{ INFO=await api("/api/info"); }catch(e){}
  const e=INFO&&INFO.eth;
  if(e){
    if(!link0 || link0.name!==e.name) link0={name:e.name, cc:e.carrier_changes, crc:e.rx_crc_errors, err:e.rx_errors};
    const d=(a,b)=>(a==null||b==null)?"n/d":(a-b);
    const cc=d(e.carrier_changes,link0.cc), crc=d(e.rx_crc_errors,link0.crc), er=d(e.rx_errors,link0.err);
    $("#linklive").innerHTML='<div class="stats" style="grid-template-columns:repeat(3,1fr)">'+
      '<div><b style="color:'+(e.carrier===false?"var(--red)":"var(--cyan)")+'">'+(e.carrier===false?"NO":(e.speed?e.speed:"Sí"))+'</b><span>'+(e.carrier===false?"enlace":"Mbps")+'</span></div>'+
      '<div><b style="color:'+(cc>0?"var(--red)":"inherit")+'">'+cc+'</b><span>caídas de enlace</span></div>'+
      '<div><b style="color:'+(crc>0?"var(--red)":"inherit")+'">'+crc+'</b><span>errores CRC</span></div></div>'+
      '<div class="row" style="margin-top:8px"><span class="small mute grow">Desde que abriste esta pantalla · RX err: '+er+'</span><button class="btn sm" onclick="link0=null;pollLink()">Poner a 0</button></div>';
    $("#lkupd").textContent=new Date().toLocaleTimeString("es-ES",{hour12:false});
  } else $("#linklive").innerHTML='<div class="empty">Sin adaptador Ethernet</div>';
  linkTimer=setTimeout(pollLink,1500);
}

/* ---------------- Ping continuo ---------------- */
let PING=null, pingTimer=null, pingSamples=[], pingSince=0, cableMode=false;
async function togglePing(){
  if(PING&&PING.running){ await api("/api/ping/stop",{}); return pollPing(); }
  startPing({host:val("pghost"), size:+$("#pgsize").value, interval:+$("#pgint").value, duration:0}, false);
}
function cableTest(){ startPing({host:val("pghost"), size:1472, interval:0.05, duration:60}, true); }
async function startPing(cfg, cable){
  if(!cfg.host){toast("Pon la IP del equipo");return;}
  try{ await api("/api/ping/start",cfg); }catch(e){ toast(e.message); return; }
  $("#pgcard").hidden=false; cableMode=cable; pingSamples=[]; pingSince=0; $("#pgverdict").innerHTML=cable?'<div class="small mute" style="margin-bottom:8px">Prueba de cable: 1200 pings de 1472 bytes en 60 s. Mueve el cable y los conectores mientras tanto.</div>':"";
  pollPing();
}
async function pollPing(){
  clearTimeout(pingTimer);
  try{ PING=await api("/api/ping?since="+pingSince); }catch(e){ pingTimer=setTimeout(pollPing,2000); return; }
  if(PING.samples.length){ pingSamples=pingSamples.concat(PING.samples); pingSince=PING.samples[PING.samples.length-1][0]; if(pingSamples.length>3000) pingSamples=pingSamples.slice(-3000); }
  const s=PING.stats||{};
  const f=x=>x==null?"—":x;
  $("#pgstats").innerHTML='<div><b>'+f(s.loss)+(s.loss!=null?"%":"")+'</b><span>pérdida</span></div><div><b>'+f(s.avg)+'</b><span>media ms</span></div><div><b>'+f(s.max)+'</b><span>máx ms</span></div><div><b>'+f(s.jitter)+'</b><span>jitter ms</span></div>';
  const c=PING.counters||{};
  $("#pgcount").textContent=(PING.cfg&&PING.cfg.ip?PING.cfg.ip+" · ":"")+(s.sent||0)+" enviados, "+(s.recv||0)+" recibidos · "+(PING.elapsed||0)+" s"+
    (c.rx_crc_errors!=null?" · CRC +"+c.rx_crc_errors:"")+(c.carrier_changes!=null?" · caídas enlace +"+c.carrier_changes:"");
  drawChart();
  $("#pgbtn").textContent=PING.running?"Detener":"Ping continuo"; $("#pgbtn").className="btn grow "+(PING.running?"stop":"pri");
  if(!PING.running && cableMode && s.sent){ cableMode=false; cableVerdict(PING); }
  if(PING.running) pingTimer=setTimeout(pollPing, 500);
}
function cableVerdict(p){
  const s=p.stats, c=p.counters||{}, sp=p.link&&p.link.speed;
  const items=[];
  let st="ok";
  if(!s.recv){ st="fail"; items.push("Sin respuesta del equipo."); }
  else{
    if(s.loss>0){ st=s.loss>1?"fail":"warn"; items.push("Pérdida del "+s.loss+"% con paquetes grandes: cable dañado, empalme o conector mal crimpado."); }
    if(s.max>50 && s.avg<10){ if(st==="ok") st="warn"; items.push("Picos de latencia ("+s.max+" ms): posibles interferencias, switch saturado o cámara con mucha carga."); }
    if(c.rx_crc_errors>0){ st="fail"; items.push(c.rx_crc_errors+" errores CRC: el cable corrompe tramas."); }
    if(c.carrier_changes>0){ st="fail"; items.push("El enlace se ha caído "+c.carrier_changes+" veces: conector flojo o cable roto."); }
    if(sp===10){ if(st==="ok") st="warn"; items.push("Enlace a 10 Mbps: cable degradado o demasiado largo."); }
  }
  if(st==="ok") items.push("Sin pérdidas con 1472 bytes"+(sp?" a "+sp+" Mbps":"")+". Cable y conectores correctos para vídeo.");
  $("#pgverdict").innerHTML='<div class="verdict '+st+'">'+(st==="ok"?"CABLE OK":st==="warn"?"CABLE CON AVISOS":"CABLE CON FALLOS")+'</div><div class="small" style="margin-bottom:10px">'+items.map(esc).join("<br>")+'</div>';
}
function drawChart(){
  const cv=$("#chart"), ctx=cv.getContext("2d"), W=cv.width, H=cv.height;
  ctx.clearRect(0,0,W,H);
  const data=pingSamples.slice(-150);
  const ok=data.filter(x=>x[2]!=null).map(x=>x[2]);
  const mx=Math.max(5, ...ok)*1.15;
  ctx.strokeStyle="#1B3B68"; ctx.lineWidth=1; ctx.font="20px Inter, sans-serif"; ctx.fillStyle="#8FA9C4";
  for(let i=0;i<=4;i++){ const y=H-20-(H-40)*i/4; ctx.beginPath(); ctx.moveTo(56,y); ctx.lineTo(W-6,y); ctx.stroke(); ctx.fillText((mx*i/4).toFixed(mx<10?1:0),4,y+6); }
  if(!data.length){ ctx.fillText("Sin datos",W/2-40,H/2); return; }
  const n=150, dx=(W-62)/(n-1);
  data.forEach((p,i)=>{ if(p[2]==null){ const x=56+(i+n-data.length)*dx; ctx.fillStyle="rgba(255,90,95,.85)"; ctx.fillRect(x-2,20,4,H-40); } });
  ctx.strokeStyle="#FFA600"; ctx.lineWidth=3; ctx.beginPath(); let pen=false;
  data.forEach((p,i)=>{ const x=56+(i+n-data.length)*dx; if(p[2]==null){pen=false;return;} const y=H-20-(H-40)*p[2]/mx; if(!pen){ctx.moveTo(x,y);pen=true}else ctx.lineTo(x,y); });
  ctx.stroke();
}

/* ---------------- Puertos ---------------- */
$("#ptset").onchange=()=>{$("#ptcustom").hidden=$("#ptset").value!=="custom";};
async function scanPorts(){
  const host=val("pthost"); if(!host){toast("Pon la IP");return;}
  const set=$("#ptset").value==="custom"?val("ptcustom"):$("#ptset").value;
  const b=$("#ptbtn"); busy(b,true," Escaneando…"); $("#ptres").innerHTML="";
  try{
    const r=await api("/api/ports?host="+encodeURIComponent(host)+"&ports="+encodeURIComponent(set));
    $("#ptres").innerHTML='<div class="card"><div class="small mute" style="margin-bottom:6px">'+esc(r.host)+' · '+r.scanned+' puertos en '+r.secs+' s · '+r.open.length+' abiertos</div>'+
      (r.open.length?'<div class="list">'+r.open.map(p=>{
        const web=[80,81,85,88,8080,8081,8001,8088,8888,7001,5000].includes(p.port), tls=[443,8443,5001].includes(p.port), rtsp=[554,8554,10554].includes(p.port);
        return '<div><div class="row"><b class="mono" style="width:64px;color:var(--orange)">'+p.port+'</b><span class="grow">'+esc(p.service||"")+'</span>'+
          (web||tls?'<a class="btn sm" href="'+(tls?"https":"http")+'://'+esc(r.host)+':'+p.port+'" target="_blank" rel="noopener">Abrir</a>':'')+
          (rtsp?'<button class="btn sm" onclick="selTool(\'rtsp\');document.getElementById(\'rturl\').value=\'rtsp://'+esc(r.host)+':'+p.port+'/\'">RTSP</button>':'')+'</div>'+
          (p.banner?'<div class="small mute" style="margin-top:3px;word-break:break-word">'+esc(p.banner)+'</div>':'')+'</div>';}).join("")+'</div>'
        :'<div class="empty">Ningún puerto abierto en la lista.</div>')+'</div>';
  }catch(e){ toast(e.message); }
  busy(b,false);
}

/* ---------------- RTSP ---------------- */
const RTPL=[["Hikvision","/Streaming/Channels/101"],["Hik sub","/Streaming/Channels/102"],["Dahua","/cam/realmonitor?channel=1&subtype=0"],["Dahua sub","/cam/realmonitor?channel=1&subtype=1"],
  ["Uniview","/media/video1"],["Axis","/axis-media/media.amp"],["Hanwha","/profile2/media.smp"],["Reolink","/h264Preview_01_main"],["XMeye","/user=admin&password=&channel=1&stream=0.sdp"]];
$("#rtpl").innerHTML=RTPL.map((t,i)=>'<span class="chip" data-i="'+i+'">'+t[0]+'</span>').join("");
$$("#rtpl .chip").forEach(c=>c.onclick=()=>{ const ip=(val("rturl").match(/rtsp:\/\/([^/:@]+)/i)||[])[1]||val("pghost")||val("cmip")||"192.168.1.64"; $("#rturl").value="rtsp://"+ip+":554"+RTPL[+c.dataset.i][1]; });
async function testRtsp(){
  const url=val("rturl"); if(!/^rtsp:\/\//i.test(url)){toast("La URL debe empezar por rtsp://");return;}
  $("#rtres").innerHTML='<div class="card empty"><span class="spin" style="display:inline-block"></span></div>';
  try{
    const r=await api("/api/rtsp",{url,user:val("rtuser"),pass:$("#rtpass").value});
    const st=r.ok?(r.auth&&r.auth.startsWith("sin")?"warn":"ok"):"fail";
    $("#rtres").innerHTML='<div class="card"><div class="verdict '+st+'">'+(r.ok?"STREAM OK":"STREAM NO DISPONIBLE")+'</div><dl class="kv">'+
      kv("Respuesta",r.code||"—")+kv("Códec vídeo",r.codec||"—")+kv("Audio",r.audio||"—")+kv("Contraseña",r.auth||"—")+kv("Servidor",r.server||"—")+'</dl>'+
      (r.error?'<div class="warnbox" style="margin:10px 0 0">'+esc(r.error)+'</div>':'')+'</div>';
  }catch(e){ $("#rtres").innerHTML=""; toast(e.message); }
}

/* ---------------- Utilidades ---------------- */
function parseIP(s){ const m=String(s).trim().match(/^(\d{1,3})\.(\d{1,3})\.(\d{1,3})\.(\d{1,3})$/); if(!m) return null; const p=m.slice(1).map(Number); if(p.some(x=>x>255)) return null; return ((p[0]<<24)>>>0)+(p[1]<<16)+(p[2]<<8)+p[3]; }
const ipStr=n=>[n>>>24,(n>>>16)&255,(n>>>8)&255,n&255].join(".");
function calcSubnet(){
  const [a,b]=val("scin").split("/"); const ip=parseIP(a); let pf=b===undefined?24:+b;
  if(ip===null||isNaN(pf)||pf<0||pf>32){ $("#scout").innerHTML='<dt>—</dt><dd>Formato: 192.168.1.64/24</dd>'; return; }
  const mask=pf===0?0:(0xFFFFFFFF<<(32-pf))>>>0, net=(ip&mask)>>>0, bc=(net|(~mask>>>0))>>>0;
  const hosts=pf>=31?(pf===32?1:2):(bc-net-1);
  $("#scout").innerHTML=kv("Máscara",ipStr(mask))+kv("Red",ipStr(net)+"/"+pf)+kv("Primera IP",ipStr(pf>=31?net:net+1))+kv("Última IP",ipStr(pf>=31?bc:bc-1))+kv("Broadcast",ipStr(bc))+kv("Equipos",hosts);
}
function sameNet(){
  const a=parseIP(val("sa")), b=parseIP(val("sb")), pf=+val("sp");
  if(a===null||b===null||isNaN(pf)){ $("#sameout").innerHTML=""; return; }
  const mask=pf===0?0:(0xFFFFFFFF<<(32-pf))>>>0, same=((a&mask)>>>0)===((b&mask)>>>0);
  $("#sameout").innerHTML='<div class="verdict '+(same?"ok":"fail")+'">'+(same?"MISMA RED: se ven":"REDES DISTINTAS: no se ven")+'</div>'+
    (same?'':'<div class="small">Cambia la cámara a '+ipStr((a&mask)>>>0).split(".").slice(0,3).join(".")+'.X o usa una máscara más amplia.</div>');
}
const OUI_JS = {"28:57:BE": "Hikvision", "44:19:B6": "Hikvision", "4C:BD:8F": "Hikvision", "54:C4:15": "Hikvision", "58:03:FB": "Hikvision", "BC:AD:28": "Hikvision", "C0:56:E3": "Hikvision", "C4:2F:90": "Hikvision", "A4:14:37": "Hikvision", "18:68:CB": "Hikvision", "8C:E7:48": "Hikvision", "24:28:FD": "Hikvision", "98:DF:82": "Hikvision", "64:DB:8B": "Hikvision", "68:6D:BC": "Hikvision", "80:BE:AF": "Hikvision", "94:E1:AC": "Hikvision", "BC:5E:33": "Hikvision", "E0:BA:AD": "Hikvision", "08:54:11": "Hikvision", "10:12:FB": "Hikvision", "24:0F:9B": "Hikvision", "2C:A5:9C": "Hikvision", "34:09:62": "Hikvision", "40:AC:BF": "Hikvision", "54:8C:81": "Hikvision", "5C:34:5B": "Hikvision", "74:3F:C2": "Hikvision", "80:7C:62": "Hikvision", "88:DE:39": "Hikvision", "A4:A4:59": "Hikvision", "AC:B9:2F": "Hikvision", "AC:CB:51": "Hikvision", "B4:A3:82": "Hikvision", "C8:A7:02": "Hikvision", "D4:E8:53": "Hikvision", "E0:CA:3C": "Hikvision", "E4:D5:8B": "Hikvision", "F8:4D:FC": "Hikvision", "3C:EF:8C": "Dahua", "90:02:A9": "Dahua", "4C:11:BF": "Dahua", "14:A7:8B": "Dahua", "E0:50:8B": "Dahua", "38:AF:29": "Dahua", "08:ED:ED": "Dahua", "9C:14:63": "Dahua", "A0:BD:1D": "Dahua", "B4:4C:3B": "Dahua", "BC:32:5F": "Dahua", "C0:39:5A": "Dahua", "D4:43:0E": "Dahua", "E4:24:6C": "Dahua", "F4:B1:C2": "Dahua", "FC:5F:49": "Dahua", "24:52:6A": "Dahua", "30:DD:AA": "Dahua", "6C:1C:71": "Dahua", "74:C9:29": "Dahua", "88:26:3F": "Uniview", "48:EA:63": "Uniview", "6C:F1:7E": "Uniview", "00:40:8C": "Axis", "AC:CC:8E": "Axis", "B8:A4:4F": "Axis", "E8:27:25": "Axis", "00:09:18": "Hanwha (Samsung)", "00:16:6C": "Hanwha (Samsung)", "44:B4:23": "Hanwha (Samsung)", "00:07:5F": "Bosch", "00:04:63": "Bosch", "00:02:D1": "Vivotek", "EC:71:DB": "Reolink", "0C:75:6C": "Ezviz", "34:C6:DD": "Ezviz", "40:F4:FD": "Ezviz", "64:F2:FB": "Ezviz", "9C:8E:CD": "Ezviz", "E0:CA:94": "Ezviz", "3C:E3:6B": "Imou", "00:27:22": "Ubiquiti", "04:18:D6": "Ubiquiti", "18:E8:29": "Ubiquiti", "24:5A:4C": "Ubiquiti", "44:D9:E7": "Ubiquiti", "68:72:51": "Ubiquiti", "74:83:C2": "Ubiquiti", "78:8A:20": "Ubiquiti", "80:2A:A8": "Ubiquiti", "B4:FB:E4": "Ubiquiti", "D0:21:F9": "Ubiquiti", "E0:63:DA": "Ubiquiti", "F0:9F:C2": "Ubiquiti", "FC:EC:DA": "Ubiquiti", "14:CC:20": "TP-Link", "50:C7:BF": "TP-Link", "60:A4:B7": "TP-Link", "98:DA:C4": "TP-Link", "A0:F3:C1": "TP-Link", "B0:4E:26": "TP-Link", "C0:25:E9": "TP-Link", "E8:48:B8": "TP-Link", "F4:F2:6D": "TP-Link", "00:0C:42": "Mikrotik", "2C:C8:1B": "Mikrotik", "48:8F:5A": "Mikrotik", "4C:5E:0C": "Mikrotik", "64:D1:54": "Mikrotik", "6C:3B:6B": "Mikrotik", "B8:69:F4": "Mikrotik", "CC:2D:E0": "Mikrotik", "D4:CA:6D": "Mikrotik", "E4:8D:8C": "Mikrotik", "00:1B:54": "Cisco", "00:26:0B": "Cisco", "58:97:1E": "Cisco", "70:10:6F": "Cisco", "00:11:32": "Synology", "B8:27:EB": "Raspberry Pi", "DC:A6:32": "Raspberry Pi", "E4:5F:01": "Raspberry Pi", "D8:3A:DD": "Raspberry Pi", "00:12:12": "Xiongmai (XMeye)", "00:12:13": "Xiongmai (XMeye)", "00:12:14": "Xiongmai (XMeye)", "00:12:15": "Xiongmai (XMeye)", "00:12:16": "Xiongmai (XMeye)", "00:12:17": "Xiongmai (XMeye)"};
function macLookup(){ const h=val("macin").replace(/[^0-9a-f]/gi,"").toUpperCase(); if(h.length<6){$("#macout").textContent="";return;}
  const k=h.slice(0,2)+":"+h.slice(2,4)+":"+h.slice(4,6); $("#macout").innerHTML=OUI_JS[k]?'<b class="on-c">'+esc(OUI_JS[k])+'</b>':'<span class="mute">No está en la lista local ('+k+'). La lista incluye los fabricantes de CCTV más habituales.</span>'; }
const WC={wo:["#fff","#FF8A1E"],o:["#FF8A1E"],wg:["#fff","#2FAE4E"],g:["#2FAE4E"],wb:["#fff","#2F6FE0"],b:["#2F6FE0"],wbr:["#fff","#8B5A2B"],br:["#8B5A2B"]};
const WN={wo:"Blanco‑naranja",o:"Naranja",wg:"Blanco‑verde",g:"Verde",wb:"Blanco‑azul",b:"Azul",wbr:"Blanco‑marrón",br:"Marrón"};
const T568={B:["wo","o","wg","b","wb","g","wbr","br"],A:["wg","g","wo","b","wb","o","wbr","br"]};
function renderT568(s){
  $("#t568").innerHTML='<div class="pair">'+T568[s].map((w,i)=>{ const c=WC[w]; const bg=c.length>1?"repeating-linear-gradient(90deg,"+c[0]+" 0 10px,"+c[1]+" 10px 20px)":c[0];
    return '<b class="mono">'+(i+1)+'</b><div class="row"><div class="wire" style="background:'+bg+';width:110px"></div><span>'+WN[w]+'</span>'+([0,1,2,5].includes(i)?'<span class="badge c">100M</span>':'')+'</div>'; }).join("")+'</div>';
}
$$("#tseg button").forEach(b=>b.onclick=()=>{ $$("#tseg button").forEach(x=>x.classList.toggle("on",x===b)); renderT568(b.dataset.s); });
renderT568("B");

/* ---------------- Informe ---------------- */
function saveMeta(){ LS.set("meta",{site:val("rpsite"),tech:val("rptech")}); }
function renderReport(){
  const m=LS.get("meta",{}); $("#rpsite").value=m.site||""; $("#rptech").value=m.tech||"";
  const l=LS.get("report",[]);
  if(!l.length){ $("#rplist").innerHTML='<div class="card empty">Aún no hay cámaras probadas. Usa «Puesta en marcha» y pulsa «Guardar en informe».</div>'; return; }
  const cnt={ok:0,warn:0,fail:0}; l.forEach(r=>cnt[r.result]++);
  $("#rplist").innerHTML='<div class="small mute" style="margin:0 2px 8px">'+l.length+' cámaras · <span style="color:var(--cyan)">'+cnt.ok+' OK</span> · <span class="on-c">'+cnt.warn+' avisos</span> · <span style="color:var(--red)">'+cnt.fail+' fallos</span></div>'+
    l.map((r,i)=>'<div class="card"><div class="row"><span class="ic '+r.result+'" style="width:24px;height:24px;border-radius:50%;display:flex;align-items:center;justify-content:center;font-weight:800">'+ICON[r.result]+'</span><b class="grow">'+esc(r.name||"Cámara")+'</b><span class="mono">'+esc(r.ip)+'</span></div>'+
      '<div class="small mute" style="margin-top:4px">'+esc([r.model,r.stream,r.ping].filter(Boolean).join(" · "))+'</div><div class="row" style="margin-top:8px"><span class="small mute grow">'+fmtD(r.t)+'</span><button class="btn sm" onclick="delRep('+i+')">Quitar</button></div></div>').join("");
}
function delRep(i){ const l=LS.get("report",[]); l.splice(i,1); LS.set("report",l); renderReport(); }
function clearReport(){ if(confirm("¿Borrar todo el informe?")){ LS.set("report",[]); renderReport(); } }
function exportReportCSV(){
  const l=LS.get("report",[]), m=LS.get("meta",{}); if(!l.length){toast("Informe vacío");return;}
  const rows=[["Obra",m.site||""],["Tecnico",m.tech||""],[],["Fecha","Nombre","IP","Resultado","Modelo","MAC","N serie","Firmware","Enlace","Ping","Video","URL RTSP","Detalle"]];
  l.forEach(r=>rows.push([fmtD(r.t),r.name,r.ip,{ok:"OK",warn:"Avisos",fail:"Fallos"}[r.result],r.model,r.mac,r.serial,r.fw,r.link,r.ping,r.stream,r.rtsp,
    r.checks.filter(c=>c.s!=="ok").map(c=>c.n+": "+c.d).join(" | ")]));
  download("puesta_en_marcha_"+stamp()+".csv", rows.map(r=>r.map(c=>'"'+String(c??"").replace(/"/g,'""')+'"').join(";")).join("\r\n"));
}
function printReport(){
  const l=LS.get("report",[]), m=LS.get("meta",{}); if(!l.length){toast("Informe vacío");return;}
  const res={ok:"OK",warn:"Avisos",fail:"Fallos"}, col={ok:"#0a7fa8",warn:"#b37400",fail:"#c62828"};
  const html='<!DOCTYPE html><html lang="es"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"><title>Informe puesta en marcha</title><style>'+
    'body{font:12px/1.4 Inter,system-ui,sans-serif;color:#0b1b30;margin:24px}h1{font:800 20px Montserrat,Inter,sans-serif;margin:0 0 4px}h1 b{color:#e08f00}'+
    'table{width:100%;border-collapse:collapse;margin-top:14px}th,td{border:1px solid #c9d6e3;padding:5px 6px;text-align:left;vertical-align:top}th{background:#071B37;color:#fff;font-weight:600}'+
    '.r{font-weight:700}.m{color:#4a6078}ul{margin:0;padding-left:14px}@media print{button{display:none}}</style></head><body>'+
    '<button onclick="print()" style="float:right;padding:10px 16px;font-weight:700">Imprimir / Guardar PDF</button>'+
    '<h1>Pulse<b>Ping</b> · Informe de puesta en marcha</h1><div class="m">Obra: <b>'+esc(m.site||"—")+'</b> · Técnico: <b>'+esc(m.tech||"—")+'</b> · '+new Date().toLocaleString("es-ES")+'</div>'+
    '<div class="m" style="margin-top:4px">'+l.length+' cámaras · '+l.filter(r=>r.result==="ok").length+' OK · '+l.filter(r=>r.result==="warn").length+' con avisos · '+l.filter(r=>r.result==="fail").length+' con fallos</div>'+
    '<table><tr><th>#</th><th>Cámara</th><th>IP / MAC</th><th>Modelo / serie</th><th>Enlace</th><th>Ping</th><th>Vídeo</th><th>Resultado</th></tr>'+
    l.map((r,i)=>'<tr><td>'+(i+1)+'</td><td><b>'+esc(r.name||"—")+'</b><div class="m">'+fmtD(r.t)+'</div></td><td>'+esc(r.ip)+'<div class="m">'+esc(r.mac)+'</div></td><td>'+esc(r.model)+'<div class="m">'+esc(r.serial)+' '+esc(r.fw)+'</div></td>'+
      '<td>'+esc(r.link)+'</td><td>'+esc(r.ping)+'</td><td>'+esc(r.stream)+'</td><td class="r" style="color:'+col[r.result]+'">'+res[r.result]+
      (r.checks.some(c=>c.s!=="ok")?'<ul class="m" style="font-weight:400">'+r.checks.filter(c=>c.s!=="ok").map(c=>'<li>'+esc(c.n)+': '+esc(c.d)+'</li>').join("")+'</ul>':'')+'</td></tr>').join("")+
    '</table></body></html>';
  const w=window.open("","_blank"); if(!w){ download("informe_"+stamp()+".html",html,"text/html;charset=utf-8"); return; }
  w.document.open(); w.document.write(html); w.document.close();
}


/* ---------------- Tarjeta de red ---------------- */
function checkRangeNet(pref){
  const e=netIf(); const box=$("#netwarn");
  if(!e||!e.ip||!e.prefix){ box.innerHTML=""; return; }
  const ip=parseIP(e.ip), mask=e.prefix===0?0:(0xFFFFFFFF<<(32-e.prefix))>>>0, t=parseIP(pref+"1");
  if(t===null || ((ip&mask)>>>0)===((t&mask)>>>0)){ box.innerHTML=""; return; }
  box.innerHTML='<div class="warnbox" style="margin-top:10px">El rango '+esc(pref)+'x no es de la red del móvil ('+esc(e.ip)+'/'+e.prefix+'): no responderá nadie aunque las cámaras estén bien. '+
    '<button class="btn sm pri" style="margin-top:8px" onclick="netSheet(\''+esc(pref)+'\')">Poner IP '+esc(pref)+'250 en la tarjeta</button></div>';
}
let NETST=null;
async function netSheet(pref){
  try{ NETST=await api("/api/netcfg"); }catch(e){ toast(e.message); return; }
  const st=NETST, cur=st.ifaces.find(i=>i.name===st.current)||{};
  const sug=[...new Set([pref?pref+"250":null,"192.168.1.250","192.168.0.250","192.168.254.250","10.1.1.250","192.0.0.250"].filter(Boolean))];
  let h='<h2>Tarjeta de red</h2>'+
    '<label class="f" style="margin-top:10px">Adaptador</label><select id="nciface" onchange="ncSelect()">'+
    '<option value="">Automática (Ethernet)</option>'+st.ifaces.map(i=>'<option value="'+esc(i.name)+'"'+(st.selected===i.name?" selected":"")+'>'+esc(i.name)+' · '+esc(i.kind)+(i.ip?' · '+esc(i.ip):'')+(i.carrier===false?' · sin enlace':'')+'</option>').join("")+'</select>'+
    '<h3 style="margin-top:14px">IPs de '+esc(cur.name||"—")+'</h3><div class="list" style="margin-top:4px">'+
    ((cur.addrs&&cur.addrs.length)?cur.addrs.map(a=>'<div class="row"><b class="mono grow">'+esc(a)+'</b>'+(st.root?'<button class="btn sm" onclick="ncApply(\'del\',\''+esc(a.split("/")[0])+'\','+(+a.split("/")[1])+')">Quitar</button>':'')+'</div>').join(""):'<div class="mute">Sin IP</div>')+'</div>';
  if(!st.root){
    h+='<div class="warnbox" style="margin-top:12px"><b>El móvil no está rooteado.</b> Android no deja que una app cambie la IP. Hazlo en los ajustes:<br>'+
       '<b>Samsung:</b> Ajustes → Conexiones → Más ajustes de conexión → Ethernet → IP estática.<br>'+
       'IP sugerida: <b class="mono">'+esc(sug[0])+'</b> · máscara <b class="mono">255.255.255.0</b>.'+
       '<button class="btn pri" style="width:100%;margin-top:10px" onclick="ncApply(\'settings\')">Abrir ajustes de red</button></div>';
  } else {
    h+='<div class="row" style="margin-top:12px"><div class="grow"><label class="f">IP</label><input type="text" id="ncip" class="mono" inputmode="decimal" value="'+esc(sug[0])+'"></div>'+
       '<div style="width:74px"><label class="f">Prefijo</label><input type="number" id="ncpf" value="24" min="1" max="32"></div></div>'+
       '<div class="chips" style="margin-top:8px">'+sug.map(x=>'<span class="chip" onclick="document.getElementById(\'ncip\').value=\''+x+'\'">'+x+'</span>').join("")+'</div>'+
       '<label class="f" style="margin-top:8px">Puerta de enlace (opcional, solo IP fija)</label><input type="text" id="ncgw" class="mono" inputmode="decimal" placeholder="192.168.1.1">'+
       '<div class="acts"><button class="btn pri" onclick="ncApply(\'add\')">Añadir IP extra</button><button class="btn cy" onclick="ncApply(\'static\')">Poner solo esta IP</button>'+
       '<button class="btn" onclick="ncApply(\'dhcp\')">Volver a DHCP</button><button class="btn" onclick="ncApply(\'settings\')">Ajustes Android</button></div>'+
       '<p class="small mute" style="margin:10px 2px 0">«Añadir IP extra» mantiene la IP actual: así ves dos redes a la vez sin reconfigurar. Antes de usar una IP, comprueba con PulsePing que está libre.</p>';
  }
  h+='<pre id="nclog" class="small mono mute" style="white-space:pre-wrap;margin:10px 0 0"></pre><button class="btn" style="width:100%;margin-top:8px" onclick="closeSheet()">Cerrar</button>';
  openSheet(h);
}
async function ncSelect(){
  try{ const r=await api("/api/netcfg",{action:"select",iface:$("#nciface").value}); toast(r.msg); await refreshInfo(); netSheet(); }catch(e){ toast(e.message); }
}
async function ncApply(action, ip, pf){
  const body={action, iface:(NETST&&NETST.current)||""};
  if(action==="static"||action==="add"){ body.ip=val("ncip"); body.prefix=+val("ncpf")||24; body.gw=val("ncgw"); if(parseIP(body.ip)===null){toast("IP no válida");return;} }
  if(action==="del"){ body.ip=ip; body.prefix=pf; }
  if(action==="static" && !confirm("Se quitarán las IPs actuales de "+body.iface+" y se pondrá "+body.ip+". ¿Seguir?")) return;
  try{
    const r=await api("/api/netcfg",body); toast(r.msg||"Hecho");
    if(r.log){ const l=$("#nclog"); if(l) l.textContent=r.log; }
    if(action!=="settings"){ await refreshInfo(); setTimeout(()=>{ if($("#sheet").classList.contains("on")) netSheet(); },action==="dhcp"?3000:400); }
  }catch(e){ toast(e.message); }
}

/* ---------------- arranque ---------------- */

/* ---------------- Velocidad ---------------- */
const SPHELP={
  lan:"Contra otro equipo con PulsePing abierto (<span class='mono'>--lan</span>).",
  camera:"Mbps reales, imágenes/s y paquetes perdidos de la cámara.",
  iperf:"Contra un servidor <span class='mono'>iperf3 -s</span>.",
  internet:"La <b>subida</b> limita ver las cámaras desde fuera."};
let SPK=LS.get("spk","lan"), SPEED=null, spTimer=null, spSince=0, spSamples=[];
$$("#spkind button").forEach(b=>b.onclick=()=>spKind(b.dataset.k));
function spKind(k){
  SPK=k; LS.set("spk",k); $$("#spkind button").forEach(b=>b.classList.toggle("on",b.dataset.k===k));
  $("#sphelp").innerHTML=SPHELP[k]; $("#sp-host").style.display=(k==="lan"||k==="iperf")?"":"none"; $("#sp-cam").hidden=k!=="camera";
  $("#spport").value = k==="iperf" ? 5201 : 8080;
  $("#sphostlbl").textContent = k==="iperf" ? "IP del servidor iperf3" : "IP del otro equipo";
  const tl=SPEED&&SPEED.tools; let w="";
  if(tl && k==="iperf" && !tl.iperf3) w="Falta iperf3 en el móvil. En Termux: <b class='mono'>pkg install iperf3</b>";
  $("#sptool").innerHTML = w ? '<div class="warnbox" style="margin:10px 0 0">'+w+'</div>' : "";
}
async function toggleSpeed(){
  if(SPEED&&SPEED.running){ await api("/api/speed/stop",{}); return pollSpeed(); }
  const b={kind:SPK, seconds:+$("#spsecs").value};
  if(SPK==="lan"||SPK==="iperf"){ b.host=val("sphost"); b.port=+$("#spport").value||0; if(!b.host){toast("Pon la IP de destino");return;} }
  if(SPK==="camera"){ const c=val("spcam"); if(!c){toast("Pon la IP o la URL de la cámara");return;}
    if(/^rtsp:/i.test(c)) b.url=c; else b.host=c; b.user=val("spuser"); b.pass=$("#sppass").value; }
  try{ await api("/api/speed/start",b); }catch(e){ toast(e.message); return; }
  $("#spcard").hidden=false; spSince=0; spSamples=[]; $("#spverdict").innerHTML=""; $("#spstats").innerHTML=""; pollSpeed();
}
async function pollSpeed(){
  clearTimeout(spTimer);
  try{ SPEED=await api("/api/speed?since="+spSince); }catch(e){ spTimer=setTimeout(pollSpeed,1500); return; }
  const s=SPEED; if(s.running||(s.result&&s.result.kind)||s.error) $("#spcard").hidden=false; (s.samples||[]).forEach(x=>{spSamples.push(x); spSince=x[0];});
  $("#spbtn").textContent = s.running ? "DETENER" : "INICIAR TEST"; $("#spbtn").className = "btn big "+(s.running?"stop":"pri");
  const last=spSamples[spSamples.length-1];
  $("#spnow").textContent = s.running ? (last?fmtM(last[1]):"…") : (s.result&&s.result.kind ? fmtM(mainMbps(s.result)) : "0");
  $("#spphase").textContent = s.running ? (s.phase ? "Midiendo "+s.phase : "Conectando…") : (s.error ? "Error" : (s.result&&s.result.kind ? "Resultado" : "Listo"));
  drawSpeed();
  if(s.error && !s.running){ $("#spverdict").innerHTML='<div class="warnbox">'+esc(s.error)+'</div>'; }
  else if(!s.running && s.result && s.result.kind) renderSpeedRes(s.result);
  if(s.running) spTimer=setTimeout(pollSpeed,500);
}
function fmtM(v){ return v==null?"—":(v>=100?Math.round(v):(+v).toFixed(1)).toString().replace(".",","); }
function mainMbps(r){ return r.kind==="camera" ? (r.stream||{}).mbps : ((r.down||{}).steady||(r.down||{}).mbps); }
function renderSpeedRes(r){
  const st=(v,l,c)=>'<div><b'+(c?' style="color:'+c+'"':'')+'>'+v+'</b><span>'+l+'</span></div>';
  let h="";
  if(r.kind==="camera"){
    h=st(fmtM((r.stream||{}).mbps),"Mbps media")+st(fmtM((r.stream||{}).peak),"Mbps pico")+st(r.fps!=null?String(r.fps).replace(".",","):"—","img/s")+
      st(esc(r.codec||"—"),"códec")+st(r.rtp_lost!=null?r.rtp_lost:"—","paquetes perdidos",r.rtp_lost?"var(--red)":"")+st(r.link?r.link:"—","enlace Mbps");
  } else {
    h=st(fmtM((r.down||{}).steady||(r.down||{}).mbps),"bajada Mbps","var(--orange)")+st(fmtM((r.up||{}).steady||(r.up||{}).mbps),"subida Mbps","var(--cyan)")+
      st(r.latency!=null?String(r.latency).replace(".",","):"—","latencia ms")+st(fmtM((r.down||{}).peak),"pico bajada")+st(fmtM((r.up||{}).peak),"pico subida")+st(r.link?r.link:"—","enlace Mbps");
  }
  $("#spstats").innerHTML=h;
  const v=r.verdict||["ok",""]; const T={ok:"RED OK",warn:"REVISAR",fail:"RENDIMIENTO BAJO"};
  if(r.kind==="camera") T.ok="STREAM OK";
  $("#spverdict").innerHTML='<div class="verdict '+v[0]+'">'+T[v[0]]+'<div class="small" style="font-family:var(--body);font-weight:500;margin-top:4px;color:var(--text)">'+esc(v[1])+'</div></div>';
}
function drawSpeed(){
  const cv=$("#spchart"), ctx=cv.getContext("2d"), W=cv.width, H=cv.height, P=34;
  ctx.clearRect(0,0,W,H);
  const s=spSamples, maxT=Math.max(10,...s.map(x=>x[0])), maxV=Math.max(1,...s.map(x=>x[1]))*1.15;
  ctx.font="20px Inter,sans-serif"; ctx.fillStyle="#8FA9C4"; ctx.strokeStyle="#1B3B68"; ctx.lineWidth=1;
  for(let i=0;i<=3;i++){ const y=10+(H-P-10)*i/3; ctx.beginPath(); ctx.moveTo(P+20,y); ctx.lineTo(W-6,y); ctx.stroke();
    ctx.fillText(fmtM(maxV*(3-i)/3),4,y+6); }
  if(!s.length){ ctx.fillText("La gráfica aparece al iniciar el test",W/2-170,H/2); return; }
  const X=t=>P+20+(W-P-26)*t/maxT, Y=v=>10+(H-P-10)*(1-v/maxV);
  const col={"bajada":"#FFA600","subida":"#49D0FF","vídeo":"#FFA600"};
  let prev=null;
  s.forEach(x=>{ if(prev && prev[2]===x[2]){ ctx.strokeStyle=col[x[2]]||"#FFA600"; ctx.lineWidth=4; ctx.beginPath(); ctx.moveTo(X(prev[0]),Y(prev[1])); ctx.lineTo(X(x[0]),Y(x[1])); ctx.stroke(); } prev=x; });
  ctx.fillStyle="#8FA9C4"; ctx.fillText("0 s",P+20,H-6); ctx.fillText(Math.round(maxT)+" s",W-60,H-6);
  const ph=[...new Set(s.map(x=>x[2]))]; let lx=W/2-80;
  ph.forEach(p=>{ ctx.fillStyle=col[p]||"#FFA600"; ctx.fillRect(lx,H-18,16,6); ctx.fillStyle="#8FA9C4"; ctx.fillText(p,lx+22,H-8); lx+=120; });
}

/* ---------------- Visor ---------------- */
let VCAMS=[], VFF=false, VLAY=LS.get("vlay",4), VPAGE=0, vTimer=null, vOn=false, vGen=0;
$$("#vlay button").forEach(b=>{ b.classList.toggle("on",+b.dataset.n===VLAY); b.onclick=()=>setLay(+b.dataset.n); });
function setLay(n,page){ VLAY=n; LS.set("vlay",n); VPAGE=page||0; $$("#vlay button").forEach(x=>x.classList.toggle("on",+x.dataset.n===n)); renderView(true); }
function goView(ip){ closeSheet(); showTab("view"); $("#vip").value=ip; $("#vuser").value=val("cuser")||"admin"; $("#vpass").value=$("#cpass")?$("#cpass").value:""; $("#vpass").focus(); }
async function loadView(){ try{ const r=await api("/api/viewer"); VCAMS=r.cams||[]; VFF=!!r.ffmpeg; }catch(e){} renderView(true); }
function viewActive(on){ vOn=on; if(on) loadView(); else { vGen++; clearInterval(vTimer); $$("#vgrid img").forEach(i=>i.removeAttribute("src")); } }
async function addView(){
  const ip=val("vip"); if(!ip){ toast("Pon la IP de la cámara"); return; }
  const b=$("#vaddbtn"); busy(b,true," Buscando el vídeo…");
  try{ const c=await api("/api/viewer/add",{ip,user:val("vuser"),pass:$("#vpass").value,url:val("vurl")});
    if(c.note) toast(c.note); $("#vurl").value=""; await loadView(); VPAGE=Math.floor((VCAMS.length-1)/VLAY); renderView(true); }catch(e){ toast(e.message); }
  busy(b,false);
}
async function addNVR(){
  const ip=val("vip"); if(!ip){ toast("Pon la IP del grabador"); return; }
  const b=$("#vnvrbtn"); busy(b,true," Buscando canales (hasta 32)…");
  try{ const r=await api("/api/viewer/nvr",{ip,user:val("vuser"),pass:$("#vpass").value});
    toast(r.vendor+": "+r.channels.length+" canales con imagen"); await loadView();
    setLay(r.channels.length>4?9:4, 0); }catch(e){ toast(e.message); }
  busy(b,false);
}
async function delView(id){ await api("/api/viewer/del",{id}); VCAMS=VCAMS.filter(c=>c.id!==id); renderView(true); }
async function clearView(){ await api("/api/viewer/clear",{}); VCAMS=[]; VPAGE=0; renderView(true); }
function camLabel(c){ if(c.channel && VLAY===9) return c.name; return c.channel ? c.name+" · "+c.ip : (c.name&&c.name!==c.ip ? c.name+" · "+c.ip : c.ip); }
function frameSrc(c, mode){
  if(DEMO) return Mock.frame(c);
  if(mode==="snap" || !VFF) return "/api/snap?id="+c.id+"&t="+Date.now();
  return VLAY===1 ? "/api/live?id="+c.id+"&q=main&w=1280&fps=10" : "/api/live?id="+c.id+"&q=sub&w=640&fps=6";
}
function renderView(){
  vGen++; const gen=vGen; clearInterval(vTimer);
  const g=$("#vgrid"); g.className="vgrid"+(VLAY===1?" one":VLAY===9?" nine":"");
  const pages=Math.max(1,Math.ceil(VCAMS.length/VLAY)); if(VPAGE>=pages) VPAGE=pages-1;
  const mode = VLAY===9 ? "snap" : "live";
  $("#vinfo").innerHTML = !VCAMS.length ? "" :
    (VLAY===9 ? "Vista de 9: una imagen cada pocos segundos. Toca una cámara para verla en directo." :
     (VFF||DEMO ? "Vídeo en directo. Toca una imagen para verla grande." : "Sin ffmpeg: una imagen por segundo. Para vídeo fluido: <b class='mono'>pkg install ffmpeg</b>"));
  $("#vpages").innerHTML = VCAMS.length ? (pages>1 ? Array.from({length:pages},(_,i)=>{ const a=VCAMS[i*VLAY], z=VCAMS[Math.min(VCAMS.length,(i+1)*VLAY)-1];
      return '<span class="pg'+(i===VPAGE?' on':'')+'" onclick="VPAGE='+i+';renderView()">'+esc(VLAY===1?a.name:(a.channel&&z.channel?a.name+"–"+z.name:(i+1)))+'</span>'; }).join("") : "")+
      '<span class="grow"></span><button class="btn sm" onclick="clearView()">Quitar todas</button>' : "";
  if(!VCAMS.length){ g.innerHTML='<div class="card empty vempty">Ninguna cámara en el visor.<br>Añade una arriba o pulsa <b>Ver vídeo</b> en la pestaña Cámaras.</div>'; return; }
  const list=VCAMS.slice(VPAGE*VLAY, VPAGE*VLAY+VLAY);
  g.innerHTML=list.map(c=>'<div class="vt" id="vt'+c.id+'"><img alt="" data-id="'+c.id+'">'+
    '<div class="vmsg">Cargando…</div><div class="vbar"><span class="live"></span><b class="grow">'+esc(camLabel(c))+'</b>'+
    '<button class="vbtn" title="Pantalla completa" onclick="vFull(\''+c.id+'\')">⤢</button>'+
    (VLAY===1?'<button class="vbtn" title="Abrir en VLC" onclick="vVLC(\''+c.id+'\')">VLC</button>':'')+
    '<button class="vbtn" title="Quitar" onclick="delView(\''+c.id+'\')">✕</button></div></div>').join("");
  list.forEach((c,k)=>{ const im=document.querySelector('#vt'+c.id+' img'), m=im.nextElementSibling;
    im.onclick=()=>{ if(VLAY!==1) setLay(1, VCAMS.indexOf(c)); else setLay(LS.get("vlast",4)>1?LS.get("vlast",4):4, Math.floor(VCAMS.indexOf(c)/4)); };
    const again=()=>{ if(gen!==vGen||!vOn) return; setTimeout(()=>{ if(gen===vGen&&vOn) im.src=frameSrc(c,mode); }, DEMO?300:(mode==="snap"?2000:1000)); };
    im.onload=()=>{ m.style.display="none"; if(mode==="snap"||DEMO||!VFF) again(); };
    im.onerror=()=>{ m.style.display=""; m.textContent="Sin imagen. Revisa usuario, contraseña o la URL."+(c.note?" ("+c.note+")":""); if(mode==="snap") again(); };
    if(vOn) setTimeout(()=>{ if(gen===vGen) im.src=frameSrc(c,mode); }, mode==="snap"?k*150:0); });
  if(VLAY>1) LS.set("vlast",VLAY);
}
function vFull(id){ const e=document.getElementById("vt"+id); if(document.fullscreenElement) document.exitFullscreen(); else if(e.requestFullscreen) e.requestFullscreen(); }
function vVLC(id){ const c=VCAMS.find(x=>x.id===id); if(c) openVLC(withCreds(c.main,c.user,$("#vpass").value)); }

/* ---------------- Actualizaciones ---------------- */
let UPD=null;
async function checkUpdate(manual){
  const b=$("#updbtn"); if(manual) busy(b,true," Buscando…");
  try{
    UPD=await api("/api/update/check");
    $("#updver").textContent="v"+UPD.current;
    if(UPD.available){
      $("#updmsg").innerHTML='Hay una versión nueva: <b class="on-c">'+esc(UPD.latest)+'</b> (tienes la '+esc(UPD.current)+').';
      b.textContent="Actualizar a "+UPD.latest; b.className="btn pri"; b.style.width="100%"; b.onclick=applyUpdate;
      if(!manual) $("#updbar").hidden=false;
    } else if(manual){ $("#updmsg").textContent="Tienes la última versión ("+UPD.current+")."; }
    LS.set("updchk",Date.now());
  }catch(e){ if(manual) $("#updmsg").textContent=e.message; }
  if(manual) busy(b,false);
}
async function applyUpdate(){
  const b=$("#updbtn"); busy(b,true," Descargando…");
  try{
    const r=await api("/api/update/apply",{});
    toast(r.msg); $("#updmsg").textContent=r.msg; $("#updbar").hidden=true;
    if(r.updated){ setTimeout(()=>location.reload(), 4000); return; }
  }catch(e){ toast(e.message); $("#updmsg").textContent=e.message; }
  busy(b,false);
}

/* ---------------- Valores de fábrica ---------------- */
const FAB=[
  {n:"Hikvision",c:"#C8102E",ip:"192.168.1.64",u:"admin",p:"se crea al activar (antiguas: 12345)",pt:"80 · 554 · 8000",nt:"Firmware antiguo: 192.0.0.64. Cámaras del NVR PoE: 192.168.254.x. Herramienta: SADP."},
  {n:"Dahua",c:"#E2231A",ip:"192.168.1.108",u:"admin",p:"se crea al iniciar (antiguas: admin)",pt:"80 · 554 · 37777",nt:"Cámaras del NVR PoE: 10.1.1.x. Herramienta: ConfigTool."},
  {n:"Uniview",c:"#0068B7",ip:"192.168.1.13",u:"admin",p:"123456 (pide cambiarla)",pt:"80 · 554",nt:"Herramienta: EZTools."},
  {n:"Hanwha (Wisenet)",c:"#F37321",ip:"192.168.1.100",u:"admin",p:"se crea al entrar (antiguas: 4321)",pt:"80 · 554",nt:"Si hay DHCP toma IP automática. Herramienta: Device Manager."},
  {n:"Axis",c:"#FFCC33",ip:"192.168.0.90",u:"root",p:"se crea al entrar (antiguas: pass)",pt:"80 · 554",nt:"Usa DHCP; sin DHCP cae en 192.168.0.90. Herramienta: IP Utility."},
  {n:"Bosch",c:"#E20015",ip:"192.168.0.1",u:"service",p:"se crea al entrar",pt:"80 · 554",nt:"Usuarios: service, user, live. Herramienta: Configuration Manager."},
  {n:"Milesight",c:"#00A0E9",ip:"192.168.5.190",u:"admin",p:"ms1234 (nuevas: se crea)",pt:"80 · 554",nt:"Herramienta: Smart Tools."},
  {n:"TVT",c:"#1E50A0",ip:"192.168.226.201",u:"admin",p:"123456",pt:"80 · 554",nt:"Herramienta: IP Tool."},
  {n:"Tiandy",c:"#D9001B",ip:"192.168.1.2",u:"Admin",p:"1111",pt:"80 · 554",nt:"Usuario con A mayúscula."},
  {n:"XMeye (Xiongmai)",c:"#2D9CDB",ip:"192.168.1.10",u:"admin",p:"vacía",pt:"80 · 554 · 34567",nt:"Cámaras genéricas. Herramienta: DeviceManager."},
  {n:"Ubiquiti UniFi",c:"#006FFF",ip:"192.168.1.20",u:"ubnt",p:"ubnt",pt:"80 · 554",nt:"Con UniFi Protect se adoptan solas."},
  {n:"Vivotek",c:"#E60012",ip:"",u:"root",p:"se crea al entrar (antiguas: vacía)",pt:"80 · 554",nt:"DHCP; sin DHCP usa 169.254.x.x. Herramienta: Shepherd."},
  {n:"Reolink",c:"#1F6FEB",ip:"",u:"admin",p:"vacía (pide crearla)",pt:"80 · 554 · 9000",nt:"DHCP. Herramienta: Reolink Client."},
  {n:"Ezviz",c:"#00B4D8",ip:"",u:"admin",p:"código de verificación de la etiqueta",pt:"554",nt:"DHCP. Se configura desde la app Ezviz."},
  {n:"Imou",c:"#FF6A13",ip:"",u:"admin",p:"código de seguridad de la etiqueta",pt:"554 · 37777",nt:"DHCP. Base Dahua."},
  {n:"Mobotix",c:"#333F48",ip:"",u:"admin",p:"meinsm",pt:"80",nt:"IP fija 10.x.x.x según la MAC (va en la etiqueta)."},
  {n:"Pelco",c:"#0072CE",ip:"",u:"admin",p:"admin (Sarix nuevas: se crea)",pt:"80 · 554",nt:"DHCP."},
  {n:"Grandstream",c:"#0066A1",ip:"",u:"admin",p:"admin",pt:"80 · 554",nt:"DHCP."},
];
function renderFab(){
  const q=(val("fabq")||"").toLowerCase();
  $("#fablist").innerHTML='<div class="card" style="padding:2px 10px">'+FAB.filter(f=>!q||f.n.toLowerCase().includes(q)).map(f=>{
    const ini=f.n.replace(/[^A-Za-z ]/g,"").split(" ").map(w=>w[0]).join("").slice(0,2).toUpperCase();
    const pre=f.ip?f.ip.split(".").slice(0,3).join(".")+".":"";
    return '<div class="fab"><span class="mk" style="background:'+f.c+'">'+ini+'</span>'+
      '<div><b>'+esc(f.n)+'</b><div><span class="ip">'+(f.ip?esc(f.ip):'DHCP')+'</span> <span class="cr">· '+esc(f.u)+' / '+esc(f.p)+'</span></div></div>'+
      '<div class="ac">'+(f.ip?'<button class="btn sm" onclick="fabPing(\''+pre+'\')" title="Ver su red en PulsePing">Ping</button><button class="btn sm cy" onclick="netSheet(\''+pre+'\')" title="Poner una IP de su red en el móvil">Entrar</button>':'')+'</div>'+
      '<div class="nt">Puertos '+esc(f.pt)+'. '+esc(f.nt)+'</div></div>';
  }).join("")+'</div>';
}
function fabPing(pre){ showTab("scan"); $("#pref").value=pre; $("#from").value=1; $("#to").value=254; LS.set("last",{p:pre,a:1,b:254}); renderPresets(); checkRangeNet(pre); }

window.addEventListener("DOMContentLoaded", function init(){
  if(DEMO) $("#demobar").hidden=false;
  $("#ival").value=LS.get("ival",2);
  const last=LS.get("last",null); if(last){ $("#pref").value=last.p; $("#from").value=last.a; $("#to").value=last.b; }
  renderPresets(); refreshInfo(); setInterval(refreshInfo, 5000); pollScan(); renderGrid(); spKind(SPK); pollSpeed();
  api("/api/info").then(i=>{ $("#updver").textContent="v"+i.version; }).catch(()=>{});
  if(Date.now()-LS.get("updchk",0) > 86400000) setTimeout(()=>checkUpdate(false), 4000);
  try{ sessionStorage.clear(); }catch(e){}
});
</script>
<script>
/* ======== MOCK para modo demostración (no se usa con Termux) ======== */
const Mock = (()=>{
  const net="192.168.1.";
  const devs={1:{v:"TP-Link",n:"Router"},64:{v:"Hikvision",n:"DS-2CD2143G2-I"},65:{v:"Hikvision",n:"DS-2CD2143G2-I"},66:{v:"Hikvision",n:"DS-2CD2387G2-LU"},
    67:{v:"Hikvision",n:"DS-2DE4425IW"},68:{v:"Hikvision",n:"DS-2CD2143G2-I"},70:{v:"Hikvision",n:"DS-2CD1043G0-I",flap:true},108:{v:"Dahua",n:"IPC-HFW2431S"},
    109:{v:"Dahua",n:"IPC-HDW2431T"},150:{v:"Uniview",n:"IPC2124LB"},200:{v:"Hikvision",n:"DS-7616NI-K2/16P"},250:{v:"",n:""}};
  let scan=null, t0=Date.now()/1000, ping=null, mockSel=null, mockAddrs=["192.168.1.250/24"];
  const sleep=ms=>new Promise(r=>setTimeout(r,ms));
  function hosts(){ const o=[]; for(let i=scan.a;i<=scan.b;i++) o.push(i); return o; }
  function tick(){
    if(!scan||!scan.running) return;
    scan.cycle++; const now=Date.now()/1000;
    scan.hosts.forEach(h=>{ const n=+h.ip.split(".")[3], d=devs[n]; let up=!!d && h.ip.startsWith(net);
      if(d&&d.flap) up = (scan.cycle%7)<5;
      h.sent++; const was=h.up; h.ok_row=h.ok_row||0; h.fails_row=h.fails_row||0; h.max_fail_row=h.max_fail_row||0;
      if(up){ const r=+(n===1?0.6:(Math.random()*2.5+0.4)).toFixed(2); h.recv++; h.rtt=r; h.sum=(h.sum||0)+r; h.min=h.min==null?r:Math.min(h.min,r); h.max=h.max==null?r:Math.max(h.max,r); h.up=true; h.last_up=now; h.ok_row++; h.fails_row=0;
        h.mac=h.mac||((d.v==="Hikvision"?"28:57:BE":d.v==="Dahua"?"3C:EF:8C":d.v==="Uniview"?"48:EA:63":"50:C7:BF")+":"+[n,n*3,n*7].map(x=>(x%256).toString(16).padStart(2,"0").toUpperCase()).join(":"));
        h.vendor=d.v; h.name=d.n; h.ports=h.ports||(n===1?[80,443]:d.v==="Dahua"?[80,554,37777]:[80,443,554,8000]); }
      else { h.rtt=null; h.up=false; if(was) h.last_down=now; h.ok_row=0; h.fails_row++; if(h.recv) h.max_fail_row=Math.max(h.max_fail_row,h.fails_row); }
      if(was!=null && was!==h.up){ h.changes++; scan.events.push({t:now,ip:h.ip,ev:h.up?"up":"down",name:h.name||""}); }
      h.avg=h.recv?+(h.sum/h.recv).toFixed(2):null; h.loss=h.sent?+(100*(h.sent-h.recv)/h.sent).toFixed(1):null; });
    scan.last_cycle_ms=1180;
    if(!scan.continuous) scan.running=false; else scan.timer=setTimeout(tick, scan.interval*1000);
  }
  const R={
    "/api/info":()=>({version:"1.0 demo",icmp:"socket",others_active:[],eth:{name:"eth0",kind:"ethernet",ip:"192.168.1.250",prefix:24,mask:"255.255.255.0",gateway:"192.168.1.1",
      mac:"00:E0:4C:68:01:23",carrier:true,speed:100,duplex:"full",carrier_changes:2,rx_crc_errors:0,rx_errors:0}}),
    "/api/scan/start":b=>{ const m=b.range.match(/^(\d+\.\d+\.\d+\.)(\d+)-(\d+)$/); if(scan&&scan.timer) clearTimeout(scan.timer);
      scan={running:true,cycle:0,events:[],a:+m[2],b:+m[3],continuous:b.continuous,interval:Math.max(1,b.interval),hosts:[],cfg:{spec:b.range,continuous:b.continuous,interval:b.interval}};
      for(let i=+m[2];i<=+m[3];i++) scan.hosts.push({ip:m[1]+i,up:null,rtt:null,min:null,max:null,sent:0,recv:0,changes:0,mac:"",vendor:"",name:"",ports:null});
      setTimeout(tick,900); return {ok:true}; },
    "/api/scan/stop":()=>{ if(scan){scan.running=false; clearTimeout(scan.timer);} return {ok:true}; },
    "/api/scan":()=> scan?{running:scan.running,cycle:scan.cycle,hosts:scan.hosts,events:scan.events,last_cycle_ms:scan.last_cycle_ms,cfg:scan.cfg}:{running:false,cycle:0,hosts:[],events:[]},
    "/api/discover":async()=>{ await sleep(1800); return {src:"192.168.1.250",devices:[
      {ip:"192.168.1.64",source:["ONVIF","SADP"],vendor:"Hikvision",model:"DS-2CD2143G2-I",mac:"28:57:BE:40:C0:C0",serial:"DS-2CD2143G2-I20231107AAWRJ12345678",fw:"V5.7.15 build 230525",activated:true,http_port:"80",same_subnet:true,factory_ip:"Hikvision",dup_ip:true,mask:"255.255.255.0",gateway:"192.168.1.1"},
      {ip:"192.168.1.64",source:["SADP"],vendor:"Hikvision",model:"DS-2CD2143G2-I",mac:"28:57:BE:41:C3:C3",serial:"DS-2CD2143G2-I20231107AAWRJ87654321",fw:"V5.7.15 build 230525",activated:false,http_port:"80",same_subnet:true,factory_ip:"Hikvision",dup_ip:true},
      {ip:"192.168.1.66",source:["ONVIF","SADP"],vendor:"Hikvision",model:"DS-2CD2387G2-LU",mac:"28:57:BE:42:C6:C6",activated:true,same_subnet:true,http_port:"80"},
      {ip:"192.168.1.108",source:["ONVIF"],vendor:"Dahua",model:"IPC-HFW2431S-S-S2",name:"IPC",same_subnet:true,factory_ip:"Dahua",mac:"3C:EF:8C:6C:44:2C"},
      {ip:"192.168.0.64",source:["SADP"],vendor:"Hikvision",model:"DS-2CD1043G0-I",mac:"C0:56:E3:11:22:33",activated:true,same_subnet:false,mask:"255.255.255.0",gateway:"192.168.0.1"},
      {ip:"192.168.1.200",source:["ONVIF","SADP","IPv6"],vendor:"Hikvision",model:"DS-7616NI-K2/16P",mac:"28:57:BE:C8:58:58",activated:true,same_subnet:true,channels:"16",http_port:"80"},
      {ip:"10.1.1.108",source:["Dahua"],vendor:"Dahua",model:"IPC-HFW2431S-S-S2",mac:"3C:EF:8C:6C:44:2C",serial:"7B0123PAZ",fw:"2.800",same_subnet:false,net:"10.1.1.0/24",mask:"255.255.255.0",gateway:"10.1.1.1"},
      {ip:"192.168.10.10",source:["XMeye"],vendor:"Xiongmai (XMeye)",model:"DVR-8CH",mac:"00:12:12:AA:BB:CC",same_subnet:false,net:"192.168.10.0/24"},
      {ip:null,ipv6:"fe80::4aea:63ff:fe12:3456",source:["IPv6"],vendor:"Uniview",mac:"48:EA:63:12:34:56"}],
      my_net:"192.168.1.0/24",other_nets:["10.1.1.0/24","192.168.0.0/24","192.168.10.0/24"]}; },
    "/api/deepsweep":async()=>{ await sleep(2500); return {ok:true,scanned:12,found:[{ip:"192.168.1.64",vendor:"Hikvision",model:"DS-2CD2143G2-I"},{ip:"192.168.0.64",vendor:"Hikvision"},{ip:"192.168.88.1",vendor:"Mikrotik"},{ip:"10.1.1.108",vendor:"Dahua"}]}; },
    "/api/onvif/streams":async()=>{ await sleep(900); return {ok:true,streams:[{name:"mainStream",token:"Profile_1",enc:"H265",res:"2688x1520",uri:"rtsp://192.168.1.64:554/Streaming/Channels/101?transportmode=unicast&profile=Profile_1"},
      {name:"subStream",token:"Profile_2",enc:"H264",res:"640x360",uri:"rtsp://192.168.1.64:554/Streaming/Channels/102?transportmode=unicast&profile=Profile_2"}]}; },
    "/api/commission":async b=>{ await sleep(2500); const bad=b.ip.endsWith(".70");
      return {ip:b.ip,time:Date.now()/1000,secs:9.8,result:bad?"fail":"warn",device:{model:"DS-2CD2143G2-I",mac:"28:57:BE:40:C0:C0",serial:"DS-2CD2143G2-I20231107AAWRJ12345678",fw:"V5.7.15"},
      streams:bad?[]:[{ok:true,url:"rtsp://"+b.ip+":554/Streaming/Channels/101",codec:"H265"}],
      checks:[{id:"link",name:"Enlace físico",status:"ok",detail:"100 Mbps full",fix:"Normal en cámaras IP."},
        bad?{id:"ping",name:"Ping (30 × 1000 B)",status:"fail",detail:"Pérdida 13% · media 4.1 ms · máx 88.0 ms",fix:"Pérdidas o latencia alta: cable dañado, empalme, conector mal crimpado, PoE insuficiente o switch saturado."}
           :{id:"ping",name:"Ping (30 × 1000 B)",status:"ok",detail:"Pérdida 0% · media 1.2 ms · máx 2.9 ms",fix:""},
        {id:"web",name:"Acceso web",status:"ok",detail:"Puertos 80, 443 · HTTP/1.1 200 OK · Server: webserver",fix:""},
        {id:"rtspport",name:"Puerto RTSP 554",status:"ok",detail:"Abierto",fix:""},
        {id:"sdk",name:"Puerto de grabador/app",status:"ok",detail:"8000 Hikvision SDK (iVMS)",fix:""},
        {id:"onvif",name:"ONVIF",status:"ok",detail:"Responde",fix:""},
        {id:"time",name:"Hora de la cámara",status:"warn",detail:"Desfase +3712 s respecto al móvil",fix:"Configura NTP o sincroniza la hora: las grabaciones tendrán fecha incorrecta y ONVIF puede fallar."},
        bad?{id:"crc",name:"Errores CRC en el cable",status:"fail",detail:"14 durante la prueba",fix:"Errores de trama: cable o conector dañado, interferencias (cable junto a líneas eléctricas) o empalmes."}
           :{id:"stream",name:"Vídeo RTSP",status:"ok",detail:"H265 · rtsp://"+b.ip+":554/Streaming/Channels/101",fix:""}]}; },
    "/api/diagnose":async b=>{ await sleep(2200); return {steps:[
      {name:"Enlace físico",status:"ok",detail:"100 Mbps full",fix:"Normal en cámaras IP. Si el otro extremo es un switch/NVR gigabit y esperabas 1000, falla un par azul (4‑5) o marrón (7‑8)."},
      {name:"IP del móvil",status:"ok",detail:"192.168.1.250/24 · puerta de enlace 192.168.1.1"},
      {name:"Router / puerta de enlace",status:"ok",detail:"Responde en 0.6 ms"},
      {name:"Cámaras encontradas",status:"ok",detail:"6 equipos (ONVIF/SADP)"},
      {name:"Cámaras en otra subred",status:"warn",detail:"192.168.0.64",fix:"No se ven desde 192.168.1.0/24. Cambia la IP de la cámara o la del móvil."},
      {name:"IP duplicadas",status:"fail",detail:"192.168.1.64",fix:"Varios equipos con la misma IP: desconéctalos de uno en uno y cambia la IP."},
      {name:"Hikvision sin activar",status:"fail",detail:"192.168.1.64",fix:"Actívalas desde el navegador o el grabador."},
      ...(b.ip?[{name:"Ping a "+b.ip,status:"ok",detail:"1.3 ms"},{name:"Servicios de "+b.ip,status:"ok",detail:"80 HTTP (web), 554 RTSP (vídeo), 8000 Hikvision SDK (iVMS)"}]:[])]}; },
    "/api/ping/start":b=>{ ping={cfg:{ip:b.host,host:b.host},samples:[],seq:0,t0:Date.now(),dur:b.duration,int:Math.max(.2,b.interval),running:true};
      ping.timer=setInterval(()=>{ ping.seq++; const lost=b.host.endsWith(".70")&&Math.random()<.08; ping.samples.push([ping.seq,(Date.now()-ping.t0)/1000,lost?null:+(Math.random()*1.8+0.5+(Math.random()<.04?12:0)).toFixed(2)]);
        if(ping.dur && (Date.now()-ping.t0)/1000>=Math.min(ping.dur,12)){ clearInterval(ping.timer); ping.running=false; } }, ping.int*1000); return {ok:true}; },
    "/api/ping/stop":()=>{ if(ping){clearInterval(ping.timer);ping.running=false;} return {ok:true}; },
    "/api/netcfg":b=>{ if(!b||!b.action){ return {root:true,selected:mockSel,current:mockSel||"eth0",ifaces:[
        {name:"eth0",kind:"ethernet",ip:"192.168.1.250",prefix:24,carrier:true,speed:100,addrs:mockAddrs.slice()},
        {name:"wlan0",kind:"wifi",ip:null,prefix:null,carrier:false,addrs:[]}]}; }
      if(b.action==="select"){ mockSel=b.iface||null; return {ok:true,msg:"Tarjeta seleccionada: "+(b.iface||"automática")}; }
      if(b.action==="add"){ mockAddrs.push(b.ip+"/"+b.prefix); return {ok:true,msg:"IP "+b.ip+"/"+b.prefix+" aplicada en eth0",log:"$ ip addr add "+b.ip+"/"+b.prefix+" dev eth0"}; }
      if(b.action==="static"){ mockAddrs=[b.ip+"/"+b.prefix]; return {ok:true,msg:"IP "+b.ip+"/"+b.prefix+" aplicada en eth0"}; }
      if(b.action==="del"){ mockAddrs=mockAddrs.filter(a=>!a.startsWith(b.ip+"/")); return {ok:true,msg:"IP "+b.ip+" quitada"}; }
      if(b.action==="dhcp"){ mockAddrs=["192.168.1.250/24"]; return {ok:true,msg:"Tarjeta reiniciada: DHCP"}; }
      return {ok:true,msg:"Abriendo ajustes"}; },
    "/api/rtsp":async b=>{ await sleep(700); return b.url.includes("Streaming")?{ok:true,code:200,codec:"H265",audio:"PCMA",auth:"correcta",server:"Rtsp Server/3.0"}:{ok:false,code:404,error:"Ruta de stream no existe (404)",auth:"requerida"}; },
  };

  /* velocidad simulada */
  let sp=null;
  function spSnap(since){
    if(!sp) return {running:false,samples:[],result:{},tools:{iperf3:false,ffmpeg:true}};
    const t=(Date.now()-sp.t0)/1000, k=sp.b.kind, S=sp.b.seconds||8;
    const prof = k==="camera" ? [["vídeo",4.1,0.6]] : k==="internet" ? [["bajada",78,9],["subida",17,2]] : [["bajada",936,25],["subida",912,30]];
    while(sp.next<=t && sp.running){ const seg=Math.min(prof.length-1,Math.floor(sp.next/S)); const [ph,m,j]=prof[seg];
      const ramp=Math.min(1,((sp.next%S)+0.5)/1.5); sp.samples.push([+sp.next.toFixed(1),+(m*ramp+(Math.random()-.5)*2*j).toFixed(2),ph]); sp.next+=0.5;
      if(sp.next>=S*prof.length) sp.running=false; }
    sp.phase = sp.running ? prof[Math.min(prof.length-1,Math.floor(t/S))][0] : "";
    if(!sp.running && !sp.result.kind){
      const r={kind:k,link:1000};
      if(k==="camera"){ Object.assign(r,{stream:{mbps:4.06,peak:4.9,steady:4.1,secs:S},codec:"H265",fps:25,rtp_lost:0,url:"rtsp://192.168.1.64:554/Streaming/Channels/101",
        verdict:["ok","La cámara envía 4,1 Mbps (H265, 25 img/s). Llega completo, sin pérdidas."]}); }
      else if(k==="internet"){ Object.assign(r,{latency:14.2,down:{mbps:76.3,steady:77.8,peak:86},up:{mbps:16.5,steady:16.9,peak:19},
        verdict:["ok","Subida de 16,9 Mbps: unas 21 cámaras en subflujo a la vez desde fuera."]}); }
      else Object.assign(r,{latency:0.6,down:{mbps:931,steady:936,peak:958},up:{mbps:905,steady:911,peak:944},
        verdict:["ok","911 Mbps sobre un enlace de 1000 Mbps: la red rinde al 91%."]});
      sp.result=r; }
    return {running:sp.running,phase:sp.phase,cfg:sp.b,error:null,result:sp.result,samples:sp.samples.filter(x=>x[0]>since),elapsed:+t.toFixed(1),tools:{iperf3:false,ffmpeg:true}};
  }
  R["/api/speed/start"]=b=>{ if(b.kind==="iperf") throw new Error("Falta iperf3. En Termux: pkg install iperf3"); sp={b,t0:Date.now(),samples:[],next:0.5,running:true,result:{}}; return {ok:true}; };
  R["/api/update/apply"]=async()=>{ await sleep(800); return {ok:true,updated:false,msg:"Ya tienes la última versión (demo)"}; };
  R["/api/speed/stop"]=()=>{ if(sp) sp.running=false; return {ok:true}; };
  /* visor simulado */
  let vc=[], vseq=0;
  R["/api/viewer"]=()=>({cams:vc,ffmpeg:true});
  R["/api/viewer/add"]=async b=>{ await sleep(900); const n=+b.ip.split(".")[3], d=devs[n];
    if(!d||!b.ip.startsWith(net)) throw new Error("La cámara "+b.ip+" no responde");
    const c={id:String(++vseq),ip:b.ip,name:d.n||b.ip,vendor:d.v,user:b.user,main:"rtsp://"+b.ip+":554/Streaming/Channels/101",sub:"rtsp://"+b.ip+":554/Streaming/Channels/102",note:""};
    vc.push(c); return c; };
  R["/api/viewer/nvr"]=async b=>{ await sleep(1500); vc=vc.filter(c=>c.ip!==b.ip); const ch=[1,2,3,4,5,6,7,8];
    ch.forEach(n=>vc.push({id:String(++vseq),ip:b.ip,name:"CH"+n,channel:n,vendor:"Hikvision",main:"rtsp://"+b.ip+":554/Streaming/Channels/"+n+"01",sub:"",note:""}));
    return {ip:b.ip,vendor:"Hikvision",channels:ch,cams:vc.filter(c=>c.ip===b.ip)}; };
  R["/api/viewer/clear"]=()=>{ vc=[]; return {ok:true}; };
  R["/api/viewer/del"]=b=>{ vc=vc.filter(c=>c.id!==String(b.id)); return {ok:true}; };
  /* fotogramas sintéticos para la demo */
  const SC=["#2a4d3a","#3b4a5e","#4b3d2e","#25404f"];
  function frame(c){
    const cv=frame.cv||(frame.cv=document.createElement("canvas")); cv.width=640; cv.height=360; const x=cv.getContext("2d"), n=+c.id;
    const g=x.createLinearGradient(0,0,0,360); g.addColorStop(0,"#9fb4c8"); g.addColorStop(.55,"#cfd8df"); g.addColorStop(.56,SC[n%4]); g.addColorStop(1,"#1d2a22"); x.fillStyle=g; x.fillRect(0,0,640,360);
    x.fillStyle="#58626c"; x.fillRect(60+n*30,120,220,90); x.fillStyle="#3c444c"; for(let i=0;i<5;i++) x.fillRect(75+n*30+i*42,140,26,30);
    x.fillStyle="#6e7780"; x.beginPath(); x.moveTo(0,360); x.lineTo(250,205); x.lineTo(390,205); x.lineTo(640,360); x.fill();
    const t=Date.now()/1000, px=((t*40*(n%2?1:-1))%760+760)%760-60; x.fillStyle="#b23b2e"; x.fillRect(px,262,70,26); x.fillStyle="#222"; x.fillRect(px+8,284,14,8); x.fillRect(px+48,284,14,8);
    x.fillStyle="rgba(0,0,0,.45)"; x.fillRect(0,0,640,30); x.fillStyle="#fff"; x.font="16px monospace";
    x.fillText(new Date().toLocaleString("es-ES",{hour12:false}),10,21); x.fillText(c.name,640-10-x.measureText(c.name).width,21);
    return cv.toDataURL("image/jpeg",.7);
  }
  async function call(path, body){
    await sleep(120);
    const u=new URL(path,"http://x"); const p=u.pathname;
    if(p==="/api/ping"){ if(!ping) return {running:false,stats:{},samples:[]}; const since=+u.searchParams.get("since")||0; const s=ping.samples, ok=s.map(x=>x[2]).filter(x=>x!=null);
      return {running:ping.running,cfg:ping.cfg,elapsed:+((Date.now()-ping.t0)/1000).toFixed(1),samples:s.filter(x=>x[0]>since),counters:{rx_crc_errors:0,carrier_changes:0},link:{speed:100},
        stats:{sent:s.length,recv:ok.length,loss:s.length?+(100*(s.length-ok.length)/s.length).toFixed(2):null,min:ok.length?Math.min(...ok):null,max:ok.length?Math.max(...ok):null,
          avg:ok.length?+(ok.reduce((a,b)=>a+b,0)/ok.length).toFixed(2):null,jitter:ok.length>1?+(ok.slice(1).reduce((a,v,i)=>a+Math.abs(v-ok[i]),0)/(ok.length-1)).toFixed(2):null}}; }
    if(p==="/api/update/check") return {current:"1.1",latest:"1.1",available:false};
    if(p==="/api/speed") return spSnap(+u.searchParams.get("since")||0);
    if(p==="/api/ports"){ await sleep(1500); const h=u.searchParams.get("host"); return {host:h,scanned:48,secs:1.6,open:[{port:80,service:"HTTP (web)",banner:"HTTP/1.1 200 OK · Server: webserver · Título: Hikvision"},{port:443,service:"HTTPS (web)",banner:""},{port:554,service:"RTSP (vídeo)",banner:"RTSP/1.0 200 OK · Server: Rtsp Server/3.0"},{port:8000,service:"Hikvision SDK (iVMS)",banner:""}]}; }
    const f=R[p]; if(!f) throw new Error("demo: "+p); return f(body||{});
  }
  return {call, frame};
})();
</script>
</body>
</html>
"""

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


def main():
    ap = argparse.ArgumentParser(description="PulsePing (Termux)")
    ap.add_argument("--port", type=int, default=8080)
    ap.add_argument("--lan", action="store_true", help="escuchar en todas las interfaces (no solo el móvil)")
    ap.add_argument("--no-open", action="store_true", help="no abrir el navegador")
    a = ap.parse_args()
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
