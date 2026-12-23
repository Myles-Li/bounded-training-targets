"""Rebuild the theoretical rate plot with ReportLab."""
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
from math import log2
from pathlib import Path
import reportlab
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
pdfmetrics.registerFont(TTFont("Vera",str(Path(reportlab.__file__).parent/"fonts"/"Vera.ttf")))
c=Canvas("curve.pdf",pagesize=(450,168),invariant=1,initialFontName="Vera")
c.setAuthor("")
c.setTitle("Limiting gain and raw read ceiling")
ink="#162941"; teal="#00695f"; clay="#b64a2b"
def line(x,y,u,v,col,w=1):
    c.setStrokeColor(HexColor(col));c.setLineWidth(w);c.line(x,y,u,v)
def put(x,y,s,color=ink,size=10,center=False):
    c.setFont("Vera",size);c.setFillColor(HexColor(color))
    (c.drawCentredString if center else c.drawString)(x,y,s)
def entropy(p):
    return 0. if p==0 else -p*log2(p)-(1-p)*log2(1-p)
x,y,w,h=31,30,265,115
for i in range(5):
    a=i/4
    line(x,y+h*a,x+w,y+h*a,"#d6e1e3",.5)
    put(x-17,y+h*a-3,f"{a:g}",size=9,center=True)
    put(x+w*a,y-12,f"{a:g}",size=9,center=True)
put(x,y+h+10,"Limiting gain",size=10)
put(x+w/2,2,"Message bits per row",size=10,center=True)
c.setDash(4,3)
line(x,y,x+w,y+h,clay,1.3)
line(315,73,337,73,clay,1.3)
c.setDash()
line(315,126,337,126,teal,2)
p=c.beginPath();p.moveTo(x,y)
for i in range(1,401):
    a=i/400
    p.lineTo(x+w*(1-entropy((1-a)/2)),y+h*a*a)
c.setStrokeColor(HexColor(teal));c.setLineWidth(2);c.drawPath(p)
for yy,txt in [(109,"Unlimited reads"),(95,"Both target families"),(56,"One read per bit"),(42,"Same limiting rate with"),(28,"one extra row")]:
    put(315,yy,txt,size=10)
c.showPage();c.save()
