"""Post hoc common-rate sensitivity. Use the original .004 runs when available.
The two relative duplicates are tested by exact gradients instead of rerunning them.
"""
from train import (panel,held,run,seeds,loss,draw,seen,columns,torch,json,random)
def identity():
    g=torch.Generator().manual_seed(1972)
    for i in range(20):
        _,_,p,_=draw(g,32,seen)
        x=columns(g,32,5)
        y=x.gather(1,p)
        logits=torch.randn((32,10,10),generator=g,requires_grad=True)
        for name,other in [('raw2','rel1'),('raw4','rel3')]:
            def grad(mode):
                q=loss(logits.softmax(-1),x,y,p,i,mode,None)
                return q.detach(),torch.autograd.grad(q,logits)[0]
            assert all(torch.equal(j,k) for j,k in zip(grad(name),grad(other)))
if __name__=='__main__':
    identity()
    d=panel(held,600,3701)
    run(8,"ce",.004,3,32,d,0)
    for s in seeds['test']:
        arms=['raw1','raw2','raw4','book3']
        random.Random(117+s).shuffle(arms)
        for a in arms:
            print(json.dumps(run(s,a,.004,1200,32,d,8.),allow_nan=False),flush=True)
