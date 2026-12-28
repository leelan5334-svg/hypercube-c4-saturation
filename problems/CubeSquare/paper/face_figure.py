"""Detour and layer illustration for the three-face bound. Regenerate with Python and ReportLab."""
import os
from pathlib import Path
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor
from reportlab.pdfbase.pdfmetrics import registerFont
from reportlab.pdfbase.ttfonts import TTFont
base=Path(__file__).resolve().parent
fontdir=Path(os.environ.get("WINDIR","C:/Windows"))/"Fonts"
for name,windows,linux in [("Body","arial.ttf","DejaVuSans.ttf"),("Bold","arialbd.ttf","DejaVuSans-Bold.ttf")]:
    path=fontdir/windows
    if not path.is_file():
        path=Path("/usr/share/fonts/truetype/dejavu")/linux
    registerFont(TTFont(name,str(path)))
ink="#18364A"
quiet="#526D7F"
accent="#007669"
warm="#B84D21"
light="#F1F6F7"
edge="#BECED3"
white="#FFFFFF"

def start(stem,h,title):
    global c
    c=canvas.Canvas(str(base/(stem+".pdf")),pagesize=(456,h),invariant=1,pageCompression=1)
    c.setAuthor("")
    c.setTitle(title)
    c.setLineCap(1)
    c.setLineJoin(1)

def text(x,y,t,sz=9,col=ink,bold=False,alignment="left"):
    c.setFont("Bold" if bold else "Body",sz)
    c.setFillColor(HexColor(col))
    {"left":c.drawString,"mid":c.drawCentredString,"right":c.drawRightString}[alignment](x,y,t)

def segment(a,b,col=ink,width=1.7,dashed=False):
    c.setStrokeColor(HexColor(col))
    c.setLineWidth(width)
    c.setDash([3,3] if dashed else [])
    c.line(*a,*b)
    c.setDash([])

def box(x,y,w,h,col=light):
    c.setFillColor(HexColor(col))
    c.roundRect(x,y,w,h,4,stroke=0,fill=1)

def dot(p,col=ink,filled=False):
    c.setFillColor(HexColor(col if filled else white))
    c.setStrokeColor(HexColor(col))
    c.setLineWidth(1.25)
    c.circle(*p,3.6,fill=1,stroke=1)

def finish():
    c.showPage()
    c.save()

start("face",166,"Projecting a detour and reading a marked coordinate")
box(0,0,456,166)
segment((206,15),(206,151),edge,0.8)
text(14,145,"A    Select one detour in G",10.5,ink,True)
text(221,145,"B    Inspect the middle edge in a layer",10.5,ink,True)
x,y,h,g=(38,50),(166,50),(38,109),(166,109)
segment(x,y,warm,1.5,True)
segment(x,h,accent,2.1)
segment(y,g,accent,2.1)
segment(h,g,ink,3.1)
for q in (x,y): dot(q)
for q in (h,g): dot(q,ink,True)
for pos,txt in [(x,"x"),(y,"x + i"),(h,"h"),(g,"h + i")]:
    text(pos[0],pos[1]+(9 if pos[1]>80 else -15),txt,9.4,ink,True,"mid")
text(46,77,"a",9.5,accent,True)
text(153,77,"a",9.5,accent,True)
text(102,95,"root",9.0,ink,True,"mid")
text(102,57,"missing",9.0,warm,True,"mid")
text(103,12,"The two side edges use the same bit.",8.6,quiet,False,"mid")
# i is horizontal, j vertical and k tilted. In the back plane, the
# bottom edge has two isolated endpoints. Both j-sides are present.
def vertex(i,j,k): return (250+115*i+45*k,42+59*j+24*k)
for i,j,k,u,v,w in [(0,0,1,1,0,1),(0,1,0,1,1,0),(0,0,0,0,0,1),
                    (1,0,0,1,0,1),(0,0,1,0,1,1),(1,0,1,1,1,1),
                    (0,1,0,0,1,1),(1,1,0,1,1,1)]:
    segment(vertex(i,j,k),vertex(u,v,w),"#92A7B3",1.05,True)
for i in (0,1):segment(vertex(i,0,0),vertex(i,1,0),accent,2.1)
segment(vertex(0,1,1),vertex(1,1,1),accent,2.1)
segment(vertex(0,0,0),vertex(1,0,0),ink,3.1)
for i in (0,1):
    dot(vertex(i,0,0),ink,True)
    dot(vertex(i,1,0),accent,True)
    dot(vertex(i,1,1),accent,True)
    dot(vertex(i,0,1),warm)
text(241,68,"j",10.0,accent,True,"mid")
text(270,58,"k",9.5,warm,True,"mid")
text(250,27,"h",9.2,ink,True,"mid")
text(365,27,"h + i",9.2,ink,True,"mid")
text(307,28,"i",9.4,ink,True,"mid")
text(295,74,"h + k",8.5,warm,True,"mid")
text(410,74,"h + i + k",8.5,warm,True,"mid")
text(331,10,"Both hollow vertices are isolated in the layer.",8.5,quiet,False,"mid")
finish()
print("Wrote the detour and layer diagram.")
