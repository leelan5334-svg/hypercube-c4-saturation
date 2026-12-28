"""Vector figures for the hypercube note. Regenerate with Python and ReportLab."""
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

start("wedge",141,"Two detours sharing a first edge")
box(0,0,456,141)
# Two tilted squares sharing the vertical side x-h. The fourth corner belongs
# to the face through h with directions i and j, not to either lower face.
x,h=(97,21),(97,79)
xi,xj=(36,41),(158,41)
hi,hj=(36,99),(158,99)
z=(97,119)
for p in (xi,xj):
    segment(x,p,warm,1.4,True)
for p,q in [(h,hi),(h,hj),(hi,xi),(hj,xj)]:
    segment(p,q,accent,2.1)
segment(x,h,ink,2.75)
segment(hi,z,warm,1.7,True)
segment(hj,z,quiet,1.0,True)
for p in (h,hi,hj):
    dot(p,accent,True)
for p in (x,xi,xj):
    dot(p)
dot(z,quiet)
text(97,6,"x",10,bold=True,alignment="mid")
text(97,87,"h",10,bold=True,alignment="mid")
text(26,38,"x + i",9,alignment="right")
text(168,38,"x + j",9)
text(26,96,"h + i",9,alignment="right")
text(168,96,"h + j",9)
text(97,127,"h + i + j",9,alignment="mid")
segment((205,16),(205,125),edge,.8)
text(222,116,"Count a pair of paths once",11,ink,True)
text(222,96,"Both paths start with the same edge xh.",9)
text(222,82,"Their middle edges use directions i and j.",9)
text(222,61,"At least one upper side is absent.",9,warm,True)
text(222,47,"The example charges the left detour at",9)
text(222,33,"its second internal vertex, in direction j.",9)
text(222,12,"A plus sign denotes a coordinate flip.",8.0,quiet)
finish()

start("blocks",152,"Three blocks and the local witness for an ordinary edge")
box(0,0,456,152)
text(15,131,"A   Choose the centre block",10.5,ink,True)
items=[("Block 0",70,"#E9E2D7","#81461F"),("Block 1",70,"#D1EAE3",accent),("Block 2",70,"#DFE8F2","#295988")]
for ix,(txt,w,col,col2) in enumerate(items):
    xx=15+ix*73
    box(xx,98,w,22,col)
    text(xx+w/2,105,txt,9,col2,True,"mid")
for ix,word in enumerate(("edge bit j","phase 0","phase 1")):
    text(50+73*ix,84,word,8.4,quiet,False,"mid")
text(15,60,"Both endpoints are ordinary. The two blocks",8.9)
text(15,47,"outside direction j offer opposite phases.",8.9)
text(15,26,"Flipping a common bit k in the chosen block",8.9)
text(15,13,"reverses the phase of the parallel edge.",8.9)
segment((245,16),(245,136),edge,.8)
text(260,131,"B   Witness on a single face",10.5,ink,True)
a,b,u,v=(291,32),(411,32),(291,95),(411,95)
segment(a,b,warm,1.4,True)
segment(a,u,ink,2.0)
segment(b,v,ink,2.0)
segment(u,v,accent,2.4)
for p in (a,b): dot(p)
for p in (u,v): dot(p,accent,True)
text(291,105,"x + k",8.9,alignment="mid")
text(411,105,"x + j + k",8.9,alignment="mid")
text(291,16,"x",9.4,alignment="mid")
text(411,16,"x + j",9.4,alignment="mid")
text(351,82,"kept",8.5,accent,True,"mid")
text(351,39,"missing",8.5,warm,True,"mid")
text(301,60,"k",9,quiet)
text(398,60,"k",9,quiet)
finish()
print("Wrote both vector diagrams.")
