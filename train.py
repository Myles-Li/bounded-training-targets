"""One CPU thread. Run with --stage pilot, tune, test or check."""
import argparse, itertools, json, math, os, random, time
for name in ("MKL_NUM_THREADS","OMP_NUM_THREADS","OPENBLAS_NUM_THREADS"):
    os.environ[name]="1"
import torch
from torch import nn
torch.set_num_threads(1)
torch.set_num_interop_threads(1)
clock=time.perf_counter
N=10
# Sort ascending, sort descending, exchange two rows, overwrite dst with src.
# In a pair, the second instruction acts on the result of the first.
held=[(0,2),(2,1),(1,3),(3,0),(2,2),(3,3)]
dev=[(1,2),(3,1),(2,0)]
seen=[pair for pair in itertools.product(range(4),repeat=2) if pair not in held+dev]
arms="raw1 rel1 raw2 raw3 rel3 raw4 book3 line3 blind full ce joint route".split()
rates=[.0015,.004]
seeds={"pilot":[9],"tune":[412,593],"test":[713,791,859,977,1069,1163],"check":[23]}
def columns(g,k,h):
    return (torch.rand(k,N,generator=g).argsort(-1)<h).float()*2-1

def draw(g,k,patterns):
    # About 40 percent single instructions in training. Last stage is then skipped.
    pat=torch.tensor(patterns)
    if patterns==seen:
        op=pat[torch.randint(len(pat),(k,),generator=g)].clone()
        single=torch.rand(k,generator=g)<.4
        op[single,0]=torch.randint(4,(int(single.sum()),),generator=g)
    else:
        op=pat[torch.arange(k)%len(pat)]
        single=torch.zeros(k,dtype=torch.bool)
    o=op.flatten()
    key=torch.rand(2*k,N,generator=g)*2-1
    order=key.argsort(-1)
    src,dst=order[:,:1],order[:,1:2]
    rows=torch.arange(N).expand(2*k,-1)
    a,b=rows==src,rows==dst
    route=torch.where(o[:,None]==0,order,order.flip(-1))
    move=torch.where(b,src,torch.where(a & (o[:,None]==2),dst,rows))
    route=torch.where(o[:,None]>=2,move,route).view(k,2,N)
    p=torch.where(single[:,None],route[:,0],route[:,0].gather(1,route[:,1]))
    # Keys only on sort instructions, operand flags only on updates.
    feat=torch.cat([torch.eye(N).expand(2*k,-1,-1),
        torch.eye(4)[o,None,:].expand(-1,N,-1),
        torch.stack((key*(o[:,None]<2),a*(o[:,None]>=2),b*(o[:,None]>=2)),-1)],-1)
    return feat.view(k,2,N,-1),single,p,op

class Executor(nn.Module):
    def __init__(self):
        super().__init__()
        self.emb=nn.Linear(N+8,32)
        self.enc=nn.TransformerEncoderLayer(32,2,64,dropout=0,batch_first=True,norm_first=True)
        self.head=nn.Sequential(nn.LayerNorm(32),nn.Linear(32,N))
    def step(self,f,z):
        h=self.emb(torch.cat((f,z.unsqueeze(-1)),-1))
        return self.head(self.enc(h)).transpose(1,2).softmax(-1)
    def forward(self,f,s,x,joint):
        z=x if joint else torch.zeros_like(x)
        a=self.step(f[:,0],z)
        b=self.step(f[:,1],(a@z[:,:,None]).squeeze(-1) if joint else z)
        return torch.where(s[:,None,None],a,b@a)

def lloyd(line):
    # Offline table, independent of programs and seeds. Fit on the complete slice.
    X=torch.tensor([[2.*(i in u)-1 for i in range(N)]
                    for u in itertools.combinations(range(N),N//2)])
    g=torch.Generator().manual_seed(195)
    best=-1.
    for _ in range(12):
        codes=X[torch.randperm(len(X),generator=g)[:8]]
        for _ in range(30):
            rank=X@codes.T
            sign=torch.where(rank<0,-1.,1.) if line else torch.ones_like(rank)
            label=(2*rank*sign-codes.square().sum(1)).argmax(1)
            mat=torch.eye(8)[label]
            new=(mat*sign).T@X/mat.sum(0)[:,None].clamp_min(1)
            if torch.equal(new,codes): break
            codes=new
        score=(2*(X@codes.T)*(sign if line else 1)-codes.square().sum(1)).amax(1).mean().item()/N
        if score>best: best,answer=score,codes.clone()
    return answer,best

def loss(P,x,y,p,it,name,codes):
    if name=="route": return -P.gather(2,p[:,:,None]).clamp_min(1e-12).log().mean()
    if name=="blind":
        target=y[:,:,None]*x[:,None,:]*((N-1)/N)
        return ((P-1/N-target)**2).sum(-1).mean()
    if name in ("book3","line3"):
        products=x@codes.T
        line=name=="line3"
        adj=products.abs() if line else products
        ids=(2*adj-codes.square().sum(1)).argmax(1)
        if line: y=y*torch.where(products.gather(1,ids[:,None])<0,-1.,1.)
        x=codes[ids]
    if name.startswith(("raw","rel")):
        rel=name.startswith("rel")
        k=int(name[-1])+int(rel)
        ix=(torch.arange(k)+it)%N
        obs=x[:,ix]
        if rel:
            sign=obs[:,0:1]
            obs,y=obs*sign,y*sign
        x=(-obs.sum(1,keepdim=True)/(N-k)).expand(-1,N).clone()
        x[:,ix]=obs
    out=(P@x[:,:,None]).squeeze(-1)
    if name in ("ce","joint"): return -((1+y*out)/2).clamp_min(1e-7).log().mean()
    return (out-y).square().mean()

def panel(patterns,k,seed):
    g=torch.Generator().manual_seed(seed)
    f,s,p,op=draw(g,k,patterns)
    # Fresh independently drawn payloads, withheld as training instances by the program split.
    X=torch.stack([columns(g,k,h) for h in [5]*6+[2,8]],1)
    return f,s,p,op,X
@torch.no_grad()
def evaluate(net,data,joint):
    f,s,p,op,X=data
    t0=clock()
    maps=[net(f,s,x,joint) for x in (X.unbind(1) if joint else [X[:,0]])]
    P=torch.stack(maps,1).expand(-1,X.size(1),-1,-1)
    pred=(P@X[:,:,:,None]).squeeze(3).sign()
    sec=clock()-t0
    a=P.argmax(3)
    correct=a==p[:,None]
    whole=(pred==X.gather(2,p[:,None].expand_as(X))).all(2)
    metrics=[correct.float().mean((1,2)),correct.all(2)[:,0],correct.all(2).all(1),
             whole[:,:6].float().mean(1),whole[:,:6].all(1),whole[:,6:].all(1),
             whole.all(1),(a==a[:,:1]).all(2).all(1)]
    vals=torch.stack(metrics,1).double()
    masks=[torch.ones(len(f),dtype=torch.bool),(op==3).any(1),~(op==3).any(1)]
    idx=((~correct.all(2).all(1))&whole.any(1)).nonzero()
    bad=None
    if len(idx):
        i=int(idx[0,0])
        bad=dict(i=i,op=op[i].tolist(),true=p[i].tolist(),route=a[i].tolist(),
                 X=X[i].int().tolist(),pred=pred[i].int().tolist())
    return dict(metrics=[vals[m].mean(0).tolist() for m in masks],seconds=sec,example=bad)

def run(seed,name,rate,steps,k,data,cut):
    start=clock()
    torch.manual_seed(seed)
    g=torch.Generator().manual_seed(40000+seed)
    net=Executor()
    optimizer=torch.optim.AdamW(net.parameters(),lr=rate)
    codes=score=None
    if name in ("book3","line3"): codes,score=lloyd(name=="line3")
    setup=clock()-start
    elapsed=setup
    gen=target=0.
    saved=snapshot=None
    for it in range(steps):
        t0=clock()
        f,s,p,_=draw(g,k,seen)
        x=columns(g,k,N//2)
        y=x.gather(1,p)
        t1=clock()
        P=net(f,s,x,name=="joint")
        t2=clock()
        obj=loss(P,x,y,p,it,name,codes)
        t3=clock()
        optimizer.zero_grad(set_to_none=True)
        obj.backward()
        nn.utils.clip_grad_norm_(net.parameters(),1.)
        optimizer.step()
        t4=clock()
        gen+=t1-t0
        target+=t3-t2
        elapsed+=t4-t0
        if cut and elapsed<=cut and (it+1)%25==0:
            snapshot=(it+1,elapsed,{key:v.clone() for key,v in net.state_dict().items()})
    final=evaluate(net,data,name=="joint")
    if snapshot:
        step,when,state=snapshot
        net.load_state_dict(state)
        saved=dict(step=step,elapsed=when,**evaluate(net,data,name=="joint"))
    return dict(seed=seed,arm=name,rate=rate,steps=steps,setup=setup,
        elapsed=elapsed,generation=gen,target=target,score=score,
        cut=saved,final=final,wall=clock()-start)

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("--stage",choices=seeds,required=True)
    ap.add_argument("--steps",type=int,default=1200)
    ap.add_argument("--cut",type=float,default=8.)
    ap.add_argument("--tuned",default="tune.jsonl")
    args=ap.parse_args()
    stage=args.stage
    data=panel(held if stage=="test" else dev,600 if stage=="test" else 300,3701 if stage=="test" else 2809)
    run(6,"ce",.002,3,32,data,0)
    chosen={}
    if stage=="test":
        rows=[json.loads(line) for line in open(args.tuned)]
        for name in arms:
            def value(r):
                u=[z for z in rows if z["arm"]==name and z["rate"]==r]
                assert len(u)==len(seeds["tune"])
                return sum(z["final"]["metrics"][0][6] for z in u)
            chosen[name]=max(rates,key=value)
    for seed in seeds[stage]:
        jobs=[(a,r) for a in arms for r in (rates if stage=="tune" else [chosen.get(a,rates[0])])]
        random.Random(17+seed).shuffle(jobs)
        for name,r in jobs:
            if stage=="check" and name not in ("raw2","rel1","blind","ce","joint","route"):continue
            print(json.dumps(run(seed,name,r,args.steps,32,data,args.cut),allow_nan=False),flush=True)
if __name__=="__main__": main()
