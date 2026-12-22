"""Report stored measurements, using only Python standard library."""
from pathlib import Path
import statistics as st
import json, sys
def load(name):
    return [json.loads(line) for line in Path(name+".jsonl").read_text(encoding="utf8").splitlines()]
dev=load("tune")
test=load("test")
arms="raw1 rel1 raw2 raw3 rel3 raw4 book3 line3 blind full ce joint route".split()
ids=[713,791,859,977,1069,1163]
assert len(dev)==52 and len(test)==78
def subset(data,a):
    return sorted([x for x in data if x["arm"]==a],key=lambda x:(x["seed"],x["rate"]))
def val(x,j=6,k=0,key='final'):return x[key]['metrics'][k][j]
def mean(rows,j=6,k=0,key='final'):return 100*st.mean(val(x,j,k,key) for x in rows)
def f(x):return f"{x:.2f}"
def total(rows,key):return f(sum(x[key] for x in rows))
def audit(rows):
    for x in rows:
        assert x['steps']==1200 and x['cut']['elapsed']<=8 and x['cut']['step']%25==0
        for part in ['cut','final']:
            m=x[part]['metrics']
            assert all(abs(a-(b+c)/2)<1e-7 for a,b,c in zip(*m))
            assert all(0<=v<=1 for row in m for v in row)
            assert m[0][2]<=m[0][1]<=m[0][0]+1e-7
            assert m[0][6]<=m[0][4]<=m[0][3]+1e-7
            if x['arm']!='joint': assert m[0][7]==1
audit(test)
print("Means in percent. Test final: row first-route all-routes col six skew-pair eight stable | copy8 other8 | cut-route cut8 mean-steps")
for a in arms:
    t=subset(test,a)
    assert [x["seed"] for x in t]==ids
    ds=subset(dev,a)
    def score(r):
        rr=[x for x in ds if x["rate"]==r]
        assert [x['seed'] for x in rr]==[412,593]
        return mean(rr)
    r=max([.0015,.004],key=score)
    assert all(x["rate"]==r for x in t)
    print(a,r,*[f(mean(t,j)) for j in range(8)],'|',f(mean(t,k=1)),f(mean(t,k=2)),
          '|',f(mean(t,2,0,'cut')),f(mean(t,6,0,'cut')),round(st.mean(x['cut']['step'] for x in t)))
for a,b in [('rel1','raw2'),('rel3','raw4')]:
    for x,y in zip(subset(dev,a)+subset(test,a),subset(dev,b)+subset(test,b)):
        assert x['final']['metrics']==y['final']['metrics']
print("Seconds summed. arm tune-wall test-wall test-train setup data objective final-eval")
for a in arms:
    t=subset(test,a)
    print(a,total(subset(dev,a),'wall'),*[total(t,j) for j in ['wall','elapsed','setup','generation','target']],f(sum(x['final']['seconds'] for x in t)))
for label,data in [('tune',dev),('test',test)]:
    print(label,len(data),'wall',total(data,'wall'),'training',total(data,'elapsed'))
print("Eight-column success in seed order",ids)
for a in arms:print(a,*[f(100*val(x)) for x in subset(test,a)])
for a,b in [('blind','ce'),('blind','full'),('rel3','raw3'),('line3','book3'),('ce','route'),('full','ce'),('rel3','ce'),('ce','joint')]:
    for stage in ['final','cut']:
        d=[100*(val(x,key=stage)-val(y,key=stage)) for x,y in zip(subset(test,a),subset(test,b))]
        leave=[st.mean(d[:i]+d[i+1:]) for i in range(6)]
        print(a,b,stage,'delta',f(st.mean(d)),'W/T/L',sum(x>0 for x in d),d.count(0),sum(x<0 for x in d),'leave-one-out',f(min(leave)),f(max(leave)))
if '--main' not in sys.argv:
    extra=load("sensitivity")
    assert len(extra)==24
    audit(extra)
    print("Post hoc .004 wall",total(extra,"wall"),"training",total(extra,"elapsed"))
    for a in ['raw1','raw2','raw4','book3']:
        t=subset(extra,a)
        assert [x['seed'] for x in t]==ids and all(x["rate"]==.004 for x in t)
        print(a,'all-routes col eight cut8',f(mean(t,2)),f(mean(t,3)),f(mean(t)),f(mean(t,key='cut')))
