"""Audit independently of report.py and the routing code, from observed features."""
from pathlib import Path
import sys, json, itertools as it, math
from statistics import mean
root=Path(__file__).resolve().parent
sys.path.insert(0,str(root))
from train import panel,held,dev,seen,draw,columns,torch,loss,Executor,lloyd
def execute(f,single,p):
    for j in range(len(f)):
        trace=list(range(10))
        for t in range(1 if single[j] else 2):
            rows=f[j,t].tolist()
            op=rows[0][10:14].index(1.)
            if op<2:
                trace=[trace[k] for k in sorted(range(10),key=lambda k:rows[k][14],reverse=op==1)]
            else:
                x,= [k for k,z in enumerate(rows) if z[15]]
                y,= [k for k,z in enumerate(rows) if z[16]]
                if op==2:trace[x],trace[y]=trace[y],trace[x]
                else:trace[y]=trace[x]
        assert trace==p[j].tolist()
assert len(set(held+dev+seen))==len(held+dev+seen)==16
train=draw(torch.Generator().manual_seed(579),3000,seen)
execute(*train[:3])
panels=[panel(held,600,3701),panel(dev,300,2809)]
for v in panels: execute(*v[:3])
print("3900 interpreter comparisons on visible features")
def records(tag):
    return [json.loads(l) for l in (root/(tag+'.jsonl')).read_text().splitlines()]
t=records("test")
d=records("tune")
a=records("sensitivity")
count=0
for record in d+t+a:
    f,s,p,op,X=panels[int(record in d)]
    for stage in ["final","cut"]:
        e=record[stage]["example"]
        if e is None:continue
        i=e['i']
        assert e["op"]==op[i].tolist() and e['X']==X[i].tolist() and e['true']==p[i].tolist()
        valid=[[z[k] for k in e['true']]==pred for z,pred in zip(e['X'],e['pred'])]
        assert any(valid) and any(v!=e['true'] for v in e['route'])
        if stage=='final' and record in t and record['seed']==713 and record['arm']=='ce':print("713 CE",valid)
        count+=1
print("verified failure snapshots",count)
# Reconstruct table 2 using integer counts and check typeset digits.
article=(root/'paper.tex').read_text(encoding="utf-8")
labels={"raw1":"One value","rel1":"One relative bit","raw2":"Two values",
 "raw3":"Three values","rel3":"Three relative bits","raw4":"Four values",
 "book3":"Eight centroids","line3":"Eight lines","blind":"No hint, products",
 "full":"Full squared","ce":"Full cross-entropy","joint":"Joint input","route":"True routing"}
for arm,label in labels.items():
    scores={lr:sum(round(300*x['final']['metrics'][0][6]) for x in d if x['arm']==arm and x['rate']==lr) for lr in [.0015,.004]}
    rows=[x for x in t if x['arm']==arm]
    winner=max(scores,key=scores.get)
    assert len(rows)==6 and all(x['rate']==winner for x in rows)
    row, = (l for l in article.splitlines() if l.startswith(label + ' & '))
    line = row.removesuffix(r"\\").strip().split(" & ")
    assert line[1]==("H" if winner==.004 else "L")
    for j,(stage,k,n) in enumerate([('final',2,600),('final',3,3600),('final',6,600),('cut',6,600)]):
        correct=sum(round(n*x[stage]['metrics'][0][k]) for x in rows)
        assert abs(float(line[2+j])-100*correct/(6*n))<=.00501,(arm,stage,k)
    assert abs(float(line[-1])-sum(x["elapsed"] for x in rows))<.05001
print("13 typeset comparisons checked")
# Refit signed and direct books, then compare the projection score to actual conditional gains.
cube=torch.tensor([[1. if i in w else -1. for i in range(10)] for w in it.combinations(range(10),5)])
for signed in (False,True):
    book,score=lloyd(signed)
    ids=[];y=[]
    for x in cube:
        opts=[(float((x-sign*v).square().sum()),j,-sign) for j,v in enumerate(book) for sign in ([1,-1] if signed else [1])]
        _,j,sign=min(opts)
        ids.append(j);y.append(-sign*x)
    expected=sum(float(torch.stack([v for v,k in zip(y,ids) if k==j]).sum(0).square().sum())/ids.count(j) for j in set(ids))/(2520)
    print("book",signed,score,expected)
    prod=cube@book.T
    j=(2*(prod.abs() if signed else prod)-book.square().sum(1)).argmax(1)
    z=cube*torch.where(prod.gather(1,j[:,None])<0,-1.,1.) if signed else cube
    projected=sum(float(z[j==i].sum(0).square().sum())/int((j==i).sum()) for i in range(8))/2520
    assert abs(projected-expected)<1e-6 and abs(score-expected)<1e-6
    assert format(projected,'.5f') in article
# Check all sign patterns and antipodal pair identifiers on the Hamming block.
def columns15():
    H=lambda u: __import__('functools').reduce(int.__xor__,(i+1 for i in range(15) if (u>>i)&1),0)
    total=0;indices=set()
    for x in range(32768):
        j=H(x)
        c=x^(1<<(j-1) if j else 0)
        assert H(c)==0 and H(c^32767)==0
        indices.add(min(c,c^32767));total+=(x^c).bit_count()
    assert len(indices)==1024 and total==30720
    assert (15-2*total/32768)**2/15==735/64
columns15()
print("15-coordinate construction, all inputs checked")

