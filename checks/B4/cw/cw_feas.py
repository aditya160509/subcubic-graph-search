# FEASIBILITY-AWARE (R4 fix): -1 = infeasible; g feasible (>=0) requires t feasible. Collatz-Wielandt certificate: mu(G->T) = min_{t in T} max_{g in G, view s} min_{k: g_k>0} t_k / (s g)_k
import sys, itertools
from fractions import Fraction
def load(fn):
    L=open(fn).read().split(); h,n=int(L[0]),int(L[1]); v=list(map(int,L[2:])); NT=len(v)//n
    return h,[v[i*NT:(i+1)*NT] for i in range(n)]
def perms(d):
    prs=[(a,b) for a in range(d) for b in range(a+1,d)]; pid={p:i for i,p in enumerate(prs)}; np_=len(prs)
    dbl=[(i,j) for i in range(np_) for j in range(i+1,np_) if not set(prs[i])&set(prs[j])]; did={p:np_+k for k,p in enumerate(dbl)}
    out=[]
    for pi in itertools.permutations(range(d)):
        q=[pid[tuple(sorted((pi[a],pi[b])))] for a,b in prs]
        q+= [did[tuple(sorted((q[i],q[j])))] for i,j in dbl]
        out.append(q)
    return out
d=int(sys.argv[1]); hg,G=load(sys.argv[2]); ht,T=load(sys.argv[3]); P=perms(d)
GV={tuple(g[q[k]] for k in range(len(g))) for g in G for q in P}
best=None; wt=None
for t in T:
    m=max(((min((Fraction(t[k],g[k]) for k in range(len(g)) if g[k]>0),default=Fraction(0))) if all(t[k]>=0 for k in range(len(g)) if g[k]>=0) else Fraction(0)) for g in GV)
    if best is None or m<best: best,wt=m,t
j=ht-hg; import math
print(f"d={d} G=h{hg}(|G|={len(G)}) T=h{ht}: mu={best} ({float(best):.4f}) per-level {float(best)**(1/j):.4f} exponent {math.log2(float(best))/j if best>0 else float('-inf'):.3f}")
