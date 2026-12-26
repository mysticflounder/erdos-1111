# /// script
# requires-python = ">=3.10"
# dependencies = ["mpmath"]
# ///
from mpmath import mp, mpf, log, e, exp
from fractions import Fraction as F
from itertools import combinations
import random
mp.dps=60
bad=[]
# order + consequences (1),(2) in log scale, extremal (O): each parameter the 36th power of the previous
for r in range(2,13):
    prs=sorted(combinations(range(1,r+1),2),key=lambda p:(p[1],-p[0]))
    if r>=3: assert prs[:3]==[(1,2),(2,3),(1,3)]
    L={p:log(mpf(100*r**3))*mpf(36)**k for k,p in enumerate(prs)}   # ln D_e
    pos={p:k for k,p in enumerate(prs)}
    for a in range(len(prs)):
        for b in range(a+1,len(prs)):
            x,f=L[prs[a]],L[prs[b]]
            if not (-f/3 < -8*x): bad.append(('1',r,prs[a],prs[b]))
            if not (log(mpf(r))-f/4 <= -8*x): bad.append(('2',r,prs[a],prs[b]))
    # index claims in Steps 1, 3 and Lemma 2 (N)
    for i,j in prs:
        for l in range(j+1,r+1):
            assert pos[(i,j)]<pos[(i,l)]
            for k in range(i+1,l): assert pos[(k,l)]<pos[(i,l)]
        for x in range(1,i+1):
            for y in range(max(j,x+1),r+1):
                for l in range(y+1,r+1): assert pos[(x,y)]<pos[(i,l)] and i<y<l
    if not mpf(100*r**3)>=4*e*mpf(r)**(mpf(7)/4): bad.append(('S',r))
    # (N) constants at the smallest possible E
    lnE=36*log(mpf(100*r**3))
    for ok in (lnE>72, 1<=lnE/36, lnE*(F(1,36)-F(1,12)).numerator/18*1+1<=-lnE/36, 1+lnE/3<=lnE/2, lnE/12>=log(mpf(36))):
        if not ok: bad.append(('N',r))
# (S) union bound summed exactly in logs, r=2, several n
for r,n in ((2,10**3),(2,10**5),(3,10**5)):
    N=r*n; D=mpf(100*r**3); tot=mpf(0)
    for m in range(1,min(N,4000)+1):
        mu=mpf(r)**(mpf(7)/4)*m/D*(mpf(m)/N)**(mpf(3)/4); q=(3*m+1)//2
        lb=m*(1+log(mpf(N)/m))+q*(1+log(mu/q))
        claimed=m*(1-log(mpf(8)))+mpf(m)/8*log(mpf(m)/N)
        if lb>claimed+mpf(10)**-30: bad.append(('Schain',r,n,m))
        tot+=exp(claimed)
    print('S bound r,n',r,n,mp.nstr(tot,6))
# (3): exact Poisson-binomial tail vs mu^q/q!
random.seed(1)
from math import factorial
for _ in range(300):
    k=random.randint(1,9); ps=[F(random.randint(0,20),20) for _ in range(k)]
    dist=[F(1)]
    for p in ps:
        nd=[F(0)]*(len(dist)+1)
        for a,w in enumerate(dist): nd[a]+=w*(1-p); nd[a+1]+=w*p
        dist=nd
    mu=sum(ps)
    for q in range(1,k+1):
        if sum(dist[q:])>mu**q/factorial(q): bad.append(('3',ps,q))
print('bad:',bad)
