# PulsePing · herramienta de CCTV para Android

Puesta en marcha (commissioning) y localización de averías de cámaras IP con **solo el móvil y un adaptador USB‑C a RJ45**. Funciona sin internet.

## Qué hace

| Pantalla | Para qué |
|---|---|
| **PulsePing** | Ping continuo a un rango (como PingInfoView). Prefijo `192.168.1.` y tú eliges desde/hasta. **30 IPs de un vistazo**: LED naranja = online, azul = offline. Por IP: ✔ OK seguidos, ✖ fallos seguidos, totales, % pérdida, peor racha, caídas. Biblioteca de rangos típicos y rangos propios. Frecuencia configurable en segundos. Registro de caídas y exportación CSV. Tocar una IP → abrir web, puesta en marcha, ping o puertos. |
| **Cámaras** | Búsqueda ONVIF (todas las marcas) + SADP (Hikvision): modelo, MAC, nº de serie, firmware, **sin activar**, **IP duplicada**, **IP de fábrica**, **otra subred**. Obtiene las URLs RTSP por ONVIF y las abre en VLC. |
| **Visor** | Ver las cámaras en directo dentro de la app, 1 o 4 a la vez. Pones IP y contraseña y busca el stream por ONVIF (o usa la ruta típica de la marca). Pantalla completa y botón a VLC. Con `ffmpeg` es vídeo fluido; sin él, una imagen por segundo. También desde **Cámaras → Ver vídeo**. |
| **Alta** | Prueba completa de una cámara en unos 10 s: enlace, ping con carga, web, RTSP 554, puertos SDK, ONVIF, **hora de la cámara**, usuario ONVIF, **vídeo RTSP real con contraseña y códec**, errores CRC y caídas de enlace. Se guarda en el **informe de la obra** (PDF/CSV). |
| **Averías** | «¿Por qué no veo la cámara?»: diagnóstico guiado paso a paso con la solución. Contadores en directo de **caídas de enlace** y **errores CRC** para encontrar el conector malo moviendo el cable. |
| **Pruebas** | Ping continuo con gráfica · **Test de velocidad**: red local entre dos PulsePing, contra iperf3, **caudal real de una cámara** (Mbps, img/s, paquetes perdidos, códec) e internet (subida para ver desde fuera) · **Prueba de cable de 60 s** (1200 pings de 1472 bytes con veredicto) · escáner de puertos · probador RTSP · **valores de fábrica** de 18 marcas (IP, usuario y contraseña, puertos y herramienta, con botón para hacer ping o entrar en su red) · calculadora de subred · fabricante por MAC · colores T568A/B · informe. |

### Sobre la prueba de cable
El móvil **no puede medir los hilos uno a uno** (eso necesita un tester físico). Lo que sí hace PulsePing:

- comprobar si hay enlace y a qué velocidad: 1000 Mbps = 4 pares bien; 100 Mbps = solo 2 pares (normal en cámaras); 10 Mbps = cable degradado;
- detectar caídas de enlace y errores CRC;
- medir la pérdida de paquetes grandes.

Con eso se detectan la mayoría de los cables y conectores malos en la práctica.

## Instalación (una vez, unos 5 minutos)

1. Instala **Termux** desde **F‑Droid** (la versión de Google Play está desactualizada y no sirve).
2. Abre Termux y escribe:
   ```
   pkg update -y && pkg install -y python iproute2
   termux-setup-storage
   ```
   (acepta el permiso de archivos)
3. Pasa `pulseping.py` al móvil (descárgalo, aparecerá en *Descargas*) y cópialo a Termux:
   ```
   cp ~/storage/downloads/pulseping.py ~/
   ```
4. Opcional, para que arranque con una palabra:
   ```
   echo "alias pp='python ~/pulseping.py'" >> ~/.bashrc && source ~/.bashrc
   ```
5. Recomendado para el visor y el test con iperf3:
   ```
   pkg install -y ffmpeg iperf3
   ```
6. Opcional: instala **VLC** para ver el vídeo RTSP.
7. Logo: copia el archivo oficial de Pulsar Vertex como `src/logo.svg` o `src/logo.png` (fondo transparente) y ejecuta `python3 build.py`. Se incrusta tal cual en la cabecera.

## Uso en obra

1. Conecta el adaptador USB‑C a RJ45 y el cable de red.
2. **Desactiva Wi‑Fi y datos móviles** (si no, Android puede mandar el tráfico por ahí).
3. En Termux escribe `pp` (o `python ~/pulseping.py`). Se abre Chrome con PulsePing.
4. Para salir, vuelve a Termux y pulsa `Ctrl` + `C`.

### Si la red no tiene DHCP (el móvil no coge IP)
- **Samsung**: Ajustes → Conexiones → Más ajustes de conexión → Ethernet → IP estática. Pon una IP libre de la red de las cámaras, por ejemplo `192.168.1.250 / 255.255.255.0`.
- **Otros móviles** (Pixel, etc.) no dejan poner IP fija en Ethernet. Conecta a un switch donde haya router con DHCP.
- Aunque no haya IP, **Cámaras → BUSCAR** encuentra las cámaras ONVIF por IPv6.

## Actualizar
En PulsePing: **Pruebas → Utilidades → Buscar actualización** (necesita internet un momento: Wi‑Fi o datos). Descarga la última versión desde GitHub, guarda la anterior como `pulseping.py.bak` y se reinicia sola. Una vez al día avisa con una franja si hay versión nueva.

A mano: `curl -L -o ~/pulseping.py https://raw.githubusercontent.com/tatiaun-del/pulseping/main/pulseping.py`

## Archivos

- `pulseping.py`: la app completa en un solo archivo. Es lo único que va al móvil.
- `pulseping_demo.html`: la interfaz con datos simulados, para verla en cualquier navegador.
- `src/`: código fuente (`server.py` + `ui.html`). `python build.py` regenera `pulseping.py`.

Opciones: `python pulseping.py --port 8080 --lan --no-open`. Con `--lan` puedes abrirla desde un portátil en la misma red.
