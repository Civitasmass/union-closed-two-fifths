"""Exact six-cell certificate and full-word posterior audit. Python 3.9+."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from math import exp, fsum, gcd, lcm, log, log1p, prod
from functools import lru_cache

def h(x):
    return -x*log(x) - (1-x)*log1p(-x) if 0 < x < 1 else 0.

def entropy(weights):
    n = sum(weights)
    return -fsum(p/n*log(p/n) for p in weights if p)

# Proof arithmetic. Natural logs from below in units of 10^-21.
UNIT = 10**21


def reduced_log(a, b):
    # b <= a <= 2b. Floor the series for 2 atanh((a-b)/(a+b)).
    u, v = a-b, a+b
    p = UNIT*u//v
    total = 0
    for j in range(1, 50, 2):
        total += 2*(p//j)
        p = p*u*u//(v*v)
    return total

LOG2 = reduced_log(2, 1)

def log_lo(a, b):
    assert a>0 and b>0
    k = a.bit_length() - b.bit_length()
    a <<= max(0, -k)
    b <<= max(0, k)
    if a < b:
        a *= 2
        k -= 1
    assert b <= a <= 2*b
    return reduced_log(a, b) + k*LOG2 + min(0, k)*150

def hb(x, n, upper=False):
    if x == 0 or x == n:
        return Q(0)
    if upper:
        return Q(-x*log_lo(x,n) - (n-x)*log_lo(n-x,n), n*UNIT)
    return Q(x*log_lo(n,x) + (n-x)*log_lo(n,n-x), n*UNIT)

import gzip, hashlib, json
from pathlib import Path

CERT_PATH = Path(__file__).resolve().parent / "cert" / "c6_v4_rows.json.gz"
CERT_GZ_SHA256 = "27d0e59f14335cdd9de9b8fddb8549d75a5ab748939c0d7ecb05077c3acdf815"
CERT_JSON_SHA256 = "911ad6c175f84f952ba76326c0a5a40f8e3ad61483a3d0d5f62a829dc3e878b6"

def load_rows():
    blob = CERT_PATH.read_bytes()
    assert hashlib.sha256(blob).hexdigest() == CERT_GZ_SHA256, "cert gzip SHA-256 mismatch"
    raw = gzip.decompress(blob)
    assert hashlib.sha256(raw).hexdigest() == CERT_JSON_SHA256, "cert JSON SHA-256 mismatch"
    return json.loads(raw)
from itertools import product
if not __debug__:
    raise RuntimeError("Assertions must be enabled")
S=Q(599989,10**6)
B=Q(778,1000)
ALPHA=Q(36,1000)
M=10**16
G=10**13
TICKS=10**12
DELTA=Q(2,10**7)
DEN=10**19
D2=DEN*DEN
QDEN=10**19
@lru_cache(None)
def binary_penalty(i,d):
    # Upper bounds for d times divergence at both endpoints, scaled by UNIT
    a=2*i+1
    b=2*d-a
    ans=[]
    for j in (i,i+1):
        t=0 if not j else -j*log_lo(a,2*j)
        if j<d:t-=(d-j)*log_lo(b,2*(d-j))
        ans.append(t)
    return ans

@lru_cache(None)
def log_tab(k):
    return log_lo(k,4096)

def quicklog(a,b):
    # log(a/b) from below. Reduce to [1,2), then the left table edge.
    assert a>0 and b>0
    k=a.bit_length()-b.bit_length()
    if k<0:a<<=-k
    else:b<<=k
    if a<b:
        a*=2
        k-=1
    index=a*4096//b
    a*=4096
    # log(1+t) >= t-t^2/2, using t rounded down in [0,1/4096]
    v=index*b
    t=(a-v)*UNIT//v
    # Add a lower bound t^3/3-t^4/4 to reduce the truncation loss.
    correction=t**3*(4*UNIT-3*t)//(12*UNIT**3)
    return log_tab(index)+k*LOG2+min(0,k)*150+t-(t*t+2*UNIT-1)//(2*UNIT)+correction

def upper_exp(y):
    # Integer >= DEN exp(y / UNIT). The proposal is untrusted.
    if y==0:return DEN
    p=max(1,round(DEN*exp(y/UNIT)))
    while quicklog(p,DEN)<y:
        p+=max(1,p//10**16)
    return p

def ceildiv(a,b):return -(-a//b)

def segment(i,d,w,tail,B,T,N):
    # B/N is the coefficient on h(z), T/N on the conditional tail
    r=2*i+1;s=2*d-r
    a,b,c,e,f=[max(1,int(x*QDEN)+1) for x in tail]
    den=a+b+c+e+f
    z=r*den
    n=2*d*den
    A=z+s*a;C=z+s*b;E=z+s*c;G=z+s*e
    H=n-A;J=n-C;K=n-E;L=n-G
    D=n**4
    y=B*quicklog(r*D2,2*d*w[0])+(N//4)*quicklog(D,A*C*E*G)
    t=B*quicklog(s,2*d)+min(T*quicklog(x*D2,den*j)+(N//4)*quicklog(D,prod4)
               for x,j,prod4 in ((a,w[1],A*J*K*L),(b,w[2],H*C*K*L),(c,w[3],H*J*E*L),
                                 (e,w[4],H*J*K*G),(f,w[5],H*J*K*L)))
    p,q=binary_penalty(i,d)
    return i*y+(d-i)*t>=(N-B)*p and (i+1)*y+(d-i-1)*t>=(N-B)*q

def check6(w,B,T,N):
    # sufficient rounded-down integer powers
    a=B//(B-3*N//4);b=T//(B-3*N//4)
    tailtotal=sum(w[1:])
    if w[0]**a+tailtotal**b*D2**(a-b)<=D2**a:return True
    wt=[x/tailtotal for x in w[1:]]
    stack=[(0,1)]
    while stack:
        i,d=stack.pop()
        if d>2**40:return False
        r=(2*i+1)/(2*d);s=1-r
        a,b,c,e,f=wt
        accepted=False
        for k in range(31):
            A=r+s*a;C=r+s*b;E=r+s*c;G=r+s*e
            H=s*(b+c+e+f);J=s*(a+c+e+f);K=s*(a+b+e+f);L=s*(a+b+c+f)
            power=N/(4*T)
            aa=wt[0]*(A/H)**power
            bb=wt[1]*(C/J)**power
            cc=wt[2]*(E/K)**power
            ee=wt[3]*(G/L)**power
            ff=wt[4];Z=aa+bb+cc+ee+ff
            a,b,c,e,f=aa/Z,bb/Z,cc/Z,ee/Z,ff/Z
            if k in (1,4,9,17,30):
                u=B*log(r*D2/w[0])-N*.25*log(A*C*E*G)
                t=B*log(s)+T*log(D2/(tailtotal*Z))-N*.25*log(H*J*K*L)
                p,q=binary_penalty(i,d)
                if min(i*u+(d-i)*t-(N-B)*p/UNIT,(i+1)*u+(d-i-1)*t-(N-B)*q/UNIT)<-d*N*1.e-9:break
                if segment(i,d,w,(a,b,c,e,f),B,T,N):
                    accepted=True
                    break
        if not accepted:
            stack.extend(((2*i,2*d),(2*i+1,2*d)))
    return True

def secondary(A,C,v):
    # mode H, primary pair flagged good receives fixed vector
    a,c=A[0],C[0]
    assert a**8+c**8<=TICKS**8
    p,u=A[1],C[1]
    assert 0<2*v<1 and p>0 and u>0 and a>0 and c>0
    assert a*p<=TICKS**2 and u*c<TICKS**2
    # generic-unit cross and reference self
    V=[Q(p,TICKS),u*v/TICKS,u*v/TICKS,u*(1-2*v)/TICKS]
    for X in [[Q(a,TICKS),Q(c,TICKS),0,0],V]:
        h,i,j,k=X
        x,y,z,t=V
        w=[h*x,i*y,i*z,j*y,j*z,k*(y+z+t)+(i+j)*t]
        # positive outward perturbation and projective iteration
        w=[ceildiv(D2*a.numerator,a.denominator)+1 for a in w]
        rho=w
        for _ in range(250):
            g=products(rho)
            rho=[max(1,round(a*b**.25)) for a,b in zip(w,g)]
            scale=sum(rho)
            rho=[max(1,a*DEN//scale) for a in rho]
        assert all(a**4*p<=(b*D2)**4 for a,b,p in zip(w,rho,products(rho))), (A,C,v,w,rho)
def products(R):
    n=sum(R);a,b,c,d=[R[0]+x for x in R[1:5]]
    e,f,g,h=n-a,n-b,n-c,n-d
    return a*b*c*d,a*f*g*h,e*b*g*h,e*f*c*h,e*f*g*d,e*f*g*h

def factors(vertices,mode,good,A,C,v,kap):
    # round all single-vertex powers up; common exponent units 1/N
    if mode=='L':
        B,T,N=3112,3112,3964
        return [(x*DEN//M,y*DEN//M,z*DEN//M,t*DEN//M) for x,y,z,t in vertices],(DEN,DEN,DEN,DEN),B,T,N
    assert mode=='H'
    B,N=778,1000
    a=36
    T=B-(2*a if good else 0)
    x,y=A[good],C[good]
    r=[0,0,0]
    if good:
        r=[quicklog(t.numerator,t.denominator) for t in (v,v,1-2*v)]
    la=quicklog(x,TICKS)
    lc=quicklog(y,TICKS)
    out=[]
    for p,*u in vertices:
        f=upper_exp(ceildiv(-B*quicklog(M,p)-a*la,B))
        out.append((f,*(upper_exp(ceildiv(-B*quicklog(M,w)-a*lc-(2*a*e if good else 0),T)) for w,e in zip(u,r))))
    shift=-a*quicklog(x,y)
    k=kap*good*UNIT//10**6
    F=tuple(upper_exp(ceildiv((8*shift if j==0 else 0)+N*k*h,16*T)) for j,h in enumerate((1,-3,9)))
    return out,F,B,T,N

def tablecheck(row,selected=None):
    lo,hi,n,P,V,mixes,tags,mask,mode,kap,r0,A,C=row
    assert len(V)==len(mask)==len(tags) and all(x in (0,1) for x in mask)
    v=Q(r0,10**10)
    assert kap>=0 and 0<2*r0<10**10
    if mode=='H':secondary(A,C,v/(1+v))
    else:assert mode=='L' and max(mask)==kap==0
    n=len(V)
    @lru_cache(65536)
    def power(t,B,T):
        return upper_exp(ceildiv(B*t*UNIT,T*M*M))
    checked=0
    for good in range(1+(mode=='H')):
        vec,F,B,T,N=factors(V,mode,good,A,C,v,kap)
        one,two,three=F[:3]
        for j,(x,y,z,t) in enumerate(vec):
            if good and not mask[j]:continue
            for k in range(j+1):
                if mask[j]*mask[k]!=good:continue
                if selected is not None and (j,k) not in selected:continue
                p,q,r,s=vec[k]
                tag=power(tags[j]*tags[k],B,T)
                common=tag*one
                last=tag*(two*(t*(q+r)+(y+z)*s)+three*t*s)
                w=(x*p,ceildiv(y*q*common,D2),ceildiv(y*r*common,D2),
                   ceildiv(z*q*common,D2),ceildiv(z*r*common,D2),ceildiv(last,D2))
                if not check6(w,B,T,N):
                    raise AssertionError(('pair',lo,j,k,good,w))
                checked+=1
    if selected is None:
        assert checked==n*(n+1)//2
    return checked
def checkrow(row,check=True):
    L,U,nodes,P,T,mixes,tags,mask,mode,kap,r0,A,C=row
    lo,hi=Q(L,TICKS),Q(U,TICKS)
    scale=1-ALPHA/4 if mode=="L" else Q(1)
    b=B/scale
    E0=(3*B-1)/scale
    assert lo<hi and nodes[0]==0 and nodes[-1]==G
    E=[hb(i,G) for i in nodes]
    Hx=[hb(i,G,True) for i in nodes]
    err=[Q(0)]*len(nodes)
    for j,(x,y) in enumerate(zip(nodes,nodes[1:])):
        assert x<y
        t=round(M/(1+exp((h(y/G)-h(x/G))*G/(y-x))))
        assert 0<t<M
        gap=max(Q(-k*log_lo(t,M)-(G-k)*log_lo(M-t,M),G*UNIT)-E[z] for z,k in ((j,x),(j+1,y)))
        err[j]=max(err[j],gap)
        err[j+1]=max(err[j+1],gap)
    a,f,g=[[Q(z,M) for z in vals] for vals in P]
    assert min(a+f+g)>=0
    def cost(i,j):
        return a[i]*(Q(nodes[j],G)-S)+f[i]*(Hx[j]+err[j]-lo)+g[i]*(hi-E[j])
    assert all(len(t)==4 and min(t)>0 for t in T)
    T=[[max(1,v) for v in row] for row in T]
    both=[v for p,i,j,k in T for v in ([p,i,j,k],[p,j,i,k])]
    margin=Q(1)
    for idx,(i,j) in enumerate(combinations_with_replacement(range(len(nodes)),2)):
        x,y=nodes[i],nodes[j]
        mix=mixes[idx]
        assert len(mix)%2==0 and min(mix)>=0 and sum(mix[1::2])==M
        assert all(0<=k<len(both) for k in mix[::2]) and len({mask[k//2] for k in mix[::2]})==1
        t=[sum(both[k][z]*v for k,v in zip(mix[::2],mix[1::2])) for z in range(4)]
        counts=(x*y,x*(G-y),(G-x)*y,(G-x)*(G-y))
        assert len(t)==4 and all((v>0 or not k) and v>=0 for v,k in zip(t,counts))
        logs=Q(sum(k*log_lo(v,M*M)for v,k in zip(t,counts)if k),G**2*UNIT)
        m=2*b*logs+E0/2*(E[i]+E[j])-(4*b-E0)/2*(err[i]+err[j])-cost(i,j)-cost(j,i)
        margin=min(m,margin)
    assert idx+1==len(mixes)
    assert scale*margin>=DELTA*hi,(L,"price",float(margin/hi))
    return tablecheck(row) if check else float(margin/hi)


# Independent full-word audit. Integer masses throughout.
from collections import namedtuple
Layer = namedtuple("Layer", "receipt cross union sites atoms")
Site = namedtuple("Site", "h u v w j surplus gain")
# Directed intervals for the independent word diagnostics. Each endpoint is
# in units of 1/UNIT. Overlap tests only detect inconsistencies. All proof
# signs are established separately by one-sided inequalities.
class Span:
    __slots__=('lo','hi')
    def __init__(self,a,b):
        assert a<=b
        self.lo=a
        self.hi=b
    def __repr__(self):
        return '[%s,%s]'%(self.lo,self.hi)
    def __add__(self,x):
        if isinstance(x,Span):return Span(self.lo+x.lo,self.hi+x.hi)
        return Span(self.lo+x,self.hi+x)
    __radd__=__add__
    def __sub__(self,x):
        if isinstance(x,Span):return Span(self.lo-x.hi,self.hi-x.lo)
        return Span(self.lo-x,self.hi-x)
    def __rsub__(self,x):
        return Span(x-self.hi,x-self.lo)
    def __mul__(self,x):
        if isinstance(x,Span):
            p=(self.lo*x.lo,self.lo*x.hi,self.hi*x.lo,self.hi*x.hi)
            return Span(min(p),max(p))
        if isinstance(x,Q):return (self*x.numerator)//x.denominator
        if x<0:return Span(self.hi*x,self.lo*x)
        return Span(self.lo*x,self.hi*x)
    __rmul__=__mul__
    def __floordiv__(self,d):
        assert d>0
        return Span(self.lo//d,-((-self.hi)//d))

def span(a):
    return a if isinstance(a,Span) else Span(a,a)

@lru_cache(100000)
def alog(n,d):
    if n==d:return Span(0,0)
    return Span(quicklog(n,d),-quicklog(d,n))

def eh(weights):
    n=sum(weights)
    return rawh(weights,n)//n

def rawh(counts,n):
    lo=hi=0
    for w in counts:
        if w:
            v=alog(n,w)
            lo+=v.lo*w
            hi+=v.hi*w
    return Span(lo,hi)

def rawbit(n,a):
    return rawh((a,n-a),n) if 0<a<n else Span(0,0)

def agree(a,b):
    a,b=span(a),span(b)
    assert max(a.lo,b.lo)<=min(a.hi,b.hi),(a,b)

def ge(a,b):
    assert span(a).hi>=span(b).lo,(a,b)

# 0 means both omitted. 1 or 2 indicates the omitted arm, 3 neither.
STATES=(0,2,1,3)
JOINT=(0,10,6,14,9,5,13,11,7,15)
SINGLES=(10,6,9,5)

@lru_cache(45000)
def stats(c):
    n=sum(c);z=c[0];t=n-z
    assert n==sum(c[k] for k in JOINT)
    j=rawh(c,n);v=rawbit(n,z)
    w=[rawbit(n,z+c[k]) for k in SINGLES]
    # Only equality in the simplex bound with v>0 occurs at a
    # singleton tail vertex. Check directly in ambiguous cases.
    if sum(w).lo<(3*v).hi:assert t==max(c[k] for k in SINGLES) or v.lo==0
    # Test both stages against an independent fixed reference.
    # Tail R=(3/8,3/8,1/4), projected reference (3/11,3/11,5/11).
    a=sum(c[k] for k in SINGLES)
    mass=2*a+sum(c[k] for k in (14,13,11,7))
    d=mass*alog(8,3)+(2*t-mass)*alog(4,1)-j+v
    for k in SINGLES:
        p=z+c[k]
        i,jj=k&3,k>>2
        b=sum(c[i+4*f] for f in (1,2,3) if f!=jj)
        b1=sum(c[f+4*jj] for f in (1,2,3) if f!=i)
        rem=n-p-b-b1
        assert min(rem,b,b1)>=0
        dp=(b+b1)*alog(11,3)+rem*alog(11,5)-rawh((b,b1,rem),n-p)
        ge(d//n,dp//n)
    return (j//n,v//n,*(a//n for a in w),(4*z+a)*Span(UNIT,UNIT)//(4*n),d//n)

def prefix(table,cut):
    d=Counter()
    for a,w in table.items():
        d[a&cut]+=w
    return d

def layer(pair,n,closed=None):
    # pair is a law on complete ordered pairs and need not be product.
    total=sum(pair.values())
    zlaw=Counter()
    group=defaultdict(list)
    for (x,y),a in pair.items():
        assert a>0 and pair[y,x]==a
        zlaw[x|y]+=a
        group[x|y].append((x,y,a))
    L=lcm(*zlaw.values())
    den=L*total
    joint={}
    crosses=[Counter() for i in range(4)]
    words={x for x,y in pair}
    pad={x:sum(((x>>i)&1)<<(4*i) for i in range(n)) for x in words}
    oldpair={pad[x]+2*pad[y]:v for (x,y),v in pair.items()}
    assert len(oldpair)==len(pair)
    # Check opposite tags, current-state and history features.
    for z,g in group.items():
        unit=L//zlaw[z]
        val=0
        tag=lambda x,y:(x+2*y+3*(x^y))%7-3
        for x,y,a in g:
            mass=0
            xy=pad[x]+2*pad[y]
            for u,v,b in g:
                w=a*b*unit
                # The likelihood identity proves the log identity
                # atom by atom, including the common denominators.
                assert w*zlaw[z]==a*b*L
                joint[xy+4*pad[u]+8*pad[v]]=w
                mass+=w
                val+=w*tag(x,y)*tag(u,v)
                crosses[0][x,u]+=w
                crosses[1][x,v]+=w
                crosses[2][y,u]+=w
                crosses[3][y,v]+=w
            assert mass==a*L
        assert val==unit*sum(a*tag(x,y) for x,y,a in g)**2
    assert sum(joint.values())==den
    assert all(w==crosses[0] for w in crosses)
    pooled=crosses[0]
    assert all(pooled[u,v]==pooled[v,u] for u,v in pooled)
    output=Counter()
    for (x,y),p in pooled.items():output[x|y]+=p
    if closed is not None:
        assert set(zlaw)==set(output)==set(closed)
    atoms=len(joint)
    Jnext=eh(joint.values());Hnext=eh(oldpair.values())
    Zn=eh(zlaw.values());On=eh(output.values())
    agree(Jnext,2*Hnext-Zn)
    Jfull=Jnext;Hfull=Hnext;Zfull=Zn;Ofull=On
    # Secondary price used solely for diagnostic tests on both layers.
    la=alog(957424289,10**9)
    lc=alog(1040805996,10**9)
    Cnext=0;sites=[];pin=0
    zhist=zlaw;ohist=output
    for i in reversed(range(n)):
        mask=(1<<(4*i))-1
        z=prefix(zhist,(1<<i)-1);o=prefix(ohist,(1<<i)-1)
        Zp=eh(z.values());Op=eh(o.values())
        past=prefix(oldpair,mask)
        hp=eh(past.values());hi=Hnext-hp
        ui=sum(rawbit(m,oldpair.get(x,0)) for x,m in past.items())//total
        ge(Zn-Zp,ui)
        cells=defaultdict(lambda:[0]*16)
        for x,a in joint.items():cells[x&mask][x>>(4*i)]=a
        joint={}
        projected=Counter()
        vals=[0]*8
        # Prefix likelihood ratio conditional on the shared prefix.
        bmask=sum(3<<(4*k) for k in range(i))
        decode={pad[x]&mask:x&((1<<i)-1) for x in words}
        direct=0
        for x,c in cells.items():
            w=sum(c);joint[x]=w
            p=x&bmask;q=(x>>2)&bmask
            zp=decode[p& (bmask//3)] | decode[(p>>1)&(bmask//3)]
            assert zp==decode[q&(bmask//3)] | decode[(q>>1)&(bmask//3)]
            direct+=w*alog(w*z[zp],L*past[p]*past[q])
            for code in JOINT:
                if c[code]:projected[p+((code&3)<<(4*i))]+=c[code]
            r=stats(tuple(c))
            for k in range(8):vals[k]+=r[k]*w
        assert len(projected)==len(oldpair)
        assert all(projected[x]==L*w for x,w in oldpair.items())
        j,v,a,b,c,d,pr,kl=(v//den for v in vals)
        w=a
        for r in (b,c,d):agree(a,r)
        ge(On-Op,w)
        ge(ui,v)
        ge(v+2*(hi-ui),j)
        ge(4*w,3*v)
        mass=eh(joint.values())
        C=2*hp-Zp-mass
        agree(C,direct//den);ge(C,0)
        agree(Jnext-mass,j)
        agree(Cnext-C,2*hi-(Zn-Zp)-j)
        Cnext=C
        gain=2*((pr*la+(UNIT-pr)*lc)//UNIT-kl)
        loss=2*hi-ui-j
        ge(loss,0)
        sites.append(Site(hi,ui,v,w,j,loss,gain))
        pin=max(pin,C.hi)
        Hnext,Zn,On,Jnext=hp,Zp,Op,mass
        oldpair,zhist,ohist=past,z,o
    agree(Cnext,0)
    agree(sum(s.h for s in sites),Hfull)
    agree(sum(s.j for s in sites),Jfull)
    agree(sum(s.surplus for s in sites),Zfull-sum(s.u for s in sites))
    ge(Ofull,sum(s.w for s in sites))
    return Layer(zlaw,pooled,output,list(reversed(sites)),atoms)

def audit(law,n,closed):
    N=sum(law.values()); hx=eh(law.values())
    assert all(0<=x<1<<n for x in law)
    cap=law if closed else None
    if closed:assert all(a==1 for a in law.values())
    else:assert any((x|y) not in law for x in law for y in law)
    A={(x,y):a*b for x,a in law.items() for y,b in law.items()}
    t=layer(A,n,cap)
    r=layer(t.cross,n,cap)
    assert t.union==r.receipt
    hz,hu,hv=[eh(w.values()) for w in (t.receipt,t.union,r.union)]
    other=Counter()
    for (x,y),w in t.cross.items():other[x]+=w
    assert set(other)==set(law) and all(other[x]*N==p*sum(other.values()) for x,p in law.items())
    if closed:
        for e in (hz,hu,hv):ge(hx,e)
    local=0
    for i,(a,b) in enumerate(zip(t.sites,r.sites)):
        mask=(1<<i)-1
        p=prefix(law,mask)
        omit=prefix({x:w for x,w in law.items() if not (x>>i)&1},mask)
        m=sum(omit.values())
        e=sum(rawbit(s,omit[u])for u,s in p.items())//N
        agree(a.h,2*e)
        agree(a.u,sum(rawbit(s*v,omit[u]*omit[t]) for u,s in p.items() for t,v in p.items())//(N*N))
        ge(b.u,a.w)
        ge(b.w+2*b.h-b.j,2*a.w+a.gain)
        ge(4*(b.w+2*b.h-b.j),7*a.w)
        f=928*a.w+36*(b.w+2*b.h-b.j)-778*a.j+1334*e
        if not closed:assert m>=(1-CLAIM)*N
        if m*S.denominator>=N*S.numerator:
            if e.hi>0:assert f.lo>=(e*DELTA*1000).hi
            else:ge(f,0)
        if m*S.denominator>=N*S.numerator or not closed:
            replay(law,i,e,a,b,m*S.denominator>=N*S.numerator)
        local+=f
    combined=964*hu+36*hv+778*hz-1778*hx
    gap=928*(hu-sum(s.w for s in t.sites))+36*(hv-sum(s.w for s in r.sites))
    agree(combined,local+gap)
    ge(gap,0)
    if not closed:
        # An independent directed interval test of the actual word inequality.
        def raw(A,lower):
            n=sum(A.values())
            if lower:return sum(p*quicklog(n,p) for p in A.values())//n
            return -(sum(p*quicklog(p,n) for p in A.values())//n)
        lower=964*raw(t.union,True)+36*raw(r.union,True)+778*raw(t.receipt,True)
        assert lower>(1778+1000*DELTA)*raw(law,False)
    return t.atoms+r.atoms

def families():
    for mask in range(1,65536):
        if mask&(mask-1):
            f=[x for x in range(16) if mask>>x&1]
            if all(mask>>(x|y)&1 for x in f for y in f):yield dict.fromkeys(f,1)

def adversaries():
    p=CLAIM.numerator;q=CLAIM.denominator
    yield {0:q-2*p,1:p,2:p},2
    yield {0:q-2*p,3:p,12:p},4
    yield {0:2*(q-p)-1,2:1,1:2*p-1,5:1},3
    c=1-S;p=c.numerator;q=c.denominator
    for k in [2,3,9,31,200,10**6,10**12]:
        yield {0:k,1:1,2:1,4:1},3
    for k in [1,2,10,10**6,10**12]:
        # The two tails are disjoint. The first marginal is exactly c.
        yield {0:(q-p)*k-1,2:1,1:p*k-1,5:1},3
        yield {0:(q-2*p)*k,3:p*k,12:p*k-k+1,4:k-1} if k>1 else {0:q-2*p,3:p,12:p},4
    yield {1:1,2:1,4:1},3
    yield {0:q-2*p,1:p,6:p},3
    yield {0:q-2*p,3:p,4:p-1,8:1},4
    # Further distinct laws with long common traces and rare shocks.
    for n in [5,8,13]:
        u=(1<<(n-2))-1
        yield {0:q-2*p, u:p-1, u+1:p-1, 2*(u+1):1, (u+1)|1:1},n
        yield {0:q-2*p, u:p, 3*(u+1):p},n
    for n in [3,4]:
        yield {x:2**bin(x).count('1')*3**(n-bin(x).count('1')) for x in range((1<<n)-1)},n

def audit_batch(jobs):
    return sum(audit(law,n,closed) for law,n,closed in jobs)

# Additional, independent reconstruction of the first-site conditional
# tables and their private labels. No optimizer output is used here except
# the pinned integer rows in cert/c6_v4_rows.json.gz checked by the universal proof.
@lru_cache(1)
def audit_rows():
    return load_rows()

@lru_cache(20000)
def labels(k,n,r):
    nodes=audit_rows()[r][2]
    from bisect import bisect_left
    j=bisect_left(nodes,k*G//n)
    if nodes[j]*n<k*G:j+=1
    if nodes[j]*n==k*G:return 1,[(j,1,1)]
    x,y=nodes[j-1:j+1]
    # kernels for observations 0 and 1, common denominator
    den=(y-x)*G*k*(n-k)
    a=n*y-k*G;b=k*G-n*x
    items=[(j-1,a*x*(n-k),a*(G-x)*k),(j,b*y*(n-k),b*(G-y)*k)]
    assert all(sum(v[h] for v in items)==den for h in (1,2))
    assert all(n*G*v[1]*k==nodes[v[0]]*n*(k*v[1]+(n-k)*v[2]) for v in items)
    return den,items

@lru_cache(50000)
def witness(r,i,j):
    if i>j:
        v,u,b=witness(r,j,i)
        return tuple(v[t] for t in STATES),tuple(u[t] for t in STATES),b
    _,_,nodes,_,V,mixes,tags,mask,*_=audit_rows()[r]
    mix=mixes[i*len(nodes)-i*(i+1)//2+j]
    idx=list(zip(mix[::2],mix[1::2]))
    val=[];tag=[]
    for d in range(4):
        terms=[(k//2,w*V[k//2][STATES[d] if k%2 else d]) for k,w in idx]
        s=sum(x for _,x in terms)
        val.append(alog(s,M*M))
        tag.append(Span(UNIT,UNIT)*sum(x*tags[k] for k,x in terms)//(M*s) if d else Span(0,0))
    return tuple(val),tuple(tag),mask[idx[0][0]//2]

@lru_cache(100000)
def observed(r,c,ind):
    _,_,_,_,_,_,_,_,mode,kap,r0,A,C=audit_rows()[r]
    x,u,a=witness(r,*ind[:2]);y,v,b=witness(r,*ind[2:])
    n=sum(c);z=c[0];t=n-z
    j=rawh(c,n)
    w=sum(rawbit(n,z+c[h]) for h in SINGLES)//4
    pr=sum(c[h] for h in SINGLES)+4*z
    flag=a*b
    g=Span(0,0)
    if mode=='H':
        g=(pr*alog(A[flag],TICKS)+(4*n-pr)*alog(C[flag],TICKS))//2
        if flag:
            mass=2*(pr-4*z)+sum(c[h] for h in (14,13,11,7))
            g-=2*(mass*alog(10**10,r0)+(2*t-mass)*alog(10**10,10**10-2*r0)
                  -j+rawbit(n,z))
    price=tag=feat=Span(0,0)
    phi=(0,1,1,-3)
    for h in JOINT:
        if c[h]:
            d,f=STATES[h%4],STATES[h//4]
            price+=c[h]*(x[d]+y[f])
            tag+=c[h]*u[d]*v[f]
            feat+=c[h]*phi[d]*phi[f]*flag
    scale=991 if mode=='L' else 1000
    cost=778*(price+tag//UNIT)+scale*kap*feat*UNIT//(16*10**6)
    assert (scale*w+36*g-778*j).lo>=cost.hi
    return j//n,w//n,g//n,price//n,tag//(UNIT*n),feat*UNIT//(16*n)

@lru_cache(60000)
def refined(r,c,forecasts):
    draws=[labels(k,n,r) for k,n in forecasts]
    total=prod(a for a,_ in draws)*sum(c)
    out=[0]*6;mass=0
    for choices in product(*(items for _,items in draws)):
        d=[0]*16
        for h in JOINT:
            if c[h]:
                d[h]=c[h]*prod(v[1+((h>>o)&1)] for o,v in enumerate(choices))
        m=sum(d)
        if m:
            mass+=m
            g=gcd(*d)
            ans=observed(r,tuple(t//g for t in d),tuple(v[0] for v in choices))
            for k,u in enumerate(ans):out[k]+=m*u
    assert mass==total
    return tuple(u//mass for u in out)

def replay(law,i,e,first,second,eligible):
    if e.hi<=0:return
    r=next((k for k,row in enumerate(audit_rows()) if
            row[0]*UNIT<=e.lo*TICKS and e.hi*TICKS<=row[1]*UNIT),None)
    if r is None:
        assert e.hi*TICKS<=100*UNIT or e.lo*TICKS>674000000000*UNIT
        return
    row=audit_rows()[r];nodes=row[2];kap=row[9]
    groups=defaultdict(list);N=sum(law.values())
    mask=(1<<i)-1
    past=prefix(law,mask)
    omit=prefix({x:w for x,w in law.items() if not x>>i&1},mask)
    fc={x:(omit[x],w) for x,w in past.items()}
    for x,a in law.items():
        for y,b in law.items():
            groups[x|y].append((x,y,a*b))
    L=lcm(*(sum(a for _,_,a in v) for v in groups.values()))
    cells=defaultdict(lambda:[0]*16)
    for v in groups.values():
        u=L//sum(a for _,_,a in v)
        for x,y,a in v:
            for X,Y,b in v:
                keys=(x,y,X,Y)
                past4=tuple(t&mask for t in keys)
                h=sum(((t>>i)&1)<<k for k,t in enumerate(keys))
                cells[past4][h]+=u*a*b
    sums=[0]*6
    assert sum(map(sum,cells.values()))==N*N*L
    for p,c in cells.items():
        g=gcd(*c)
        vals=refined(r,tuple(t//g for t in c),tuple(fc[t] for t in p))
        for k,t in enumerate(vals):sums[k]+=sum(c)*t
    j,w,g,price,tag,feature=[v//(N*N*L) for v in sums]
    ge(tag,0);ge(feature,0)
    # Independent marginal computation on single arms and their product.
    probs=Counter()
    for x,(k,n) in fc.items():
        den,items=labels(k,n,r)
        for a,v,b in items:probs[a]+=Q(k*v+(n-k)*b,N*den)
    assert sum(probs.values())==1
    assert sum(t*nodes[a] for a,t in probs.items())==sum(omit.values())*G*Q(1,N)
    ep=sum(rawbit(G,nodes[a])*t for a,t in probs.items())//G
    direct=Span(0,0)
    for a,s in probs.items():
        for b,t in probs.items():
            x=nodes[a];y=nodes[b]
            counts=x*y,x*(G-y),(G-x)*y,(G-x)*(G-y)
            direct+=sum(k*h for k,h in zip(counts,witness(r,a,b)[0]))*(2*s*t)
    agree(price,direct//G**2)
    ge(e,ep);ge(first.w,w);ge(first.j,j);ge(4*(e-ep),first.j-j)
    l2=2*second.h+second.w-second.j
    if row[8]=='H':ge(l2,2*w+g)
    else:ge(4*l2,7*w)
    scale=991 if row[8]=='L' else 1000
    lhs=928*first.w+36*l2-778*first.j+1334*e
    mid=scale*w+36*g-778*j+1334*ep-1778*(e-ep)
    rhs=778*(price+tag)+scale*kap*feature//10**6+1334*ep-1778*(e-ep)
    ge(lhs//1000,mid//1000);ge(mid//1000,rhs//1000)
    if eligible:assert (778*price+1334*ep-1778*(e-ep)).lo>=(e*DELTA*1000).hi


CLAIM=(1-S)*(1+B+DELTA)/(1+B)
assert CLAIM==Q(3556098190011,8890000000000)
CUTOFF=Q(1,10**10)

def hbound(x,upper=False):
    return hb(x.numerator,x.denominator,upper)

def endpoints():
    d=Q(7,10**12)
    assert S*hbound(1-d)>(1-d)*CUTOFF
    rate=2*S*(1-(hbound(Q(1,2),True)+2*d)/
                (1+Q(log_lo(d.denominator,d.numerator),UNIT)))
    assert (B+Q(3,4)*(1-ALPHA/4))*rate>1+B+DELTA
    # One-bit upper obstruction for these particular output weights.
    c=Q(400039,10**6)
    m=1-c
    p=m*m
    q=p+(1-p)*(m/(1+m))**2
    r=q+(m-q)**2/(1-q)
    assert ((1-ALPHA)*hbound(q,True)+ALPHA*hbound(r,True)+
            B*hbound(p,True)<(1+B)*hbound(m))
    # Independent-tail split at 2/5. The second-layer credit is positive.
    m=Q(3,5);p=m*m;v=m/(1+m);z=Q(34775,100000)
    mass=(1-p)/(1-z);q=z+(1-z)*v*v
    assert mass*hbound(q,True)<hbound(m)
    assert 2*hbound(p,True)-mass*hbound(z)<hbound(m)
    A=Q(957424289,10**9);C=Q(1040805996,10**9)
    secondary([850000000000,957424289000],[960000000000,1040805996000],Q(3,11))
    pbar=p+(1-p)*v*v
    gain=2*(pbar*log_lo(A.numerator,A.denominator)+
            (1-pbar)*log_lo(C.numerator,C.denominator))/UNIT
    assert gain>0
    assert (mass*hbound(q)+B*(2*hbound(p)-mass*hbound(z,True))+
            ALPHA*gain>(1+B+DELTA)*hbound(m,True))

    # Local two-table obstruction to the whole family of site scores.
    # Here the private split is allowed in both projected pair histories.
    m=1-Q(40229,100000);p=m*m;v=m/(1+m)
    z=Q(34341828,10**8);mass=(1-p)/(1-z)
    q=z+(1-z)*v*v;r=q+(1-q)*(v/(1+v))**2
    assert 0<z<p<1 and 0<mass<1
    assert mass*hbound(q,True)<hbound(m)
    assert mass*(hbound(q,True)+hbound(r,True))<2*hbound(m)
    assert 2*hbound(p,True)-mass*hbound(z)<hbound(m)
    # Finite masking example at causal strength theta=1/2.
    c=Q(2,5);n=100000
    v=c+c*(1-c)**2/2
    t=(c+v)/2
    u=1/(2-v)
    assert c<t<v<u<1
    assert 1/(4*n*(t-c)**2)+Q(1,n)<c
    # c^n and u^n are bounded above by 1/n via (1/x)^n.
    assert max(c,u)**10<Q(1,2) and 2**(n//10)>n
    eps=1/(4*n*(v-t)**2)+Q(1,n)
    eta=1/(4*n*(u-t)**2)+Q(1,n)
    assert 2*eta<1
    eprime=eta/(1-2*eta)
    # L = n^2 * 5^n so n/(c^n L) <= 1/n
    assert (4*Q(1,n)+2*(eps+eprime))*hbound(Q(1,2),True)<hbound(c)/20

    # A tighter obstruction specific to the averaged second-stage bound.
    m=1-Q(40001230,10**8)
    p=m*m;v=m/(1+m)
    z=Q(34632,10**5);x=z+(1-z)*v;q=z+(1-z)*v*v
    mass=(1-p)/(1-z)
    pooled=p+(1-p)*v*v
    r=pooled+(1-pooled)*(v/(1+v))**2
    assert 0<z<p<1 and 0<q<x<1
    def nlog(y):
        return -Q(log_lo(y.numerator,y.denominator),UNIT)
    assert nlog(1-x)<=Q(10,3)*x*x and nlog(x)<=Q(10,3)*(1-x)**2
    assert mass*min(x/m,(1-x)/(1-m))*Q(3,20)*(q/x)**2>=2*ALPHA
    assert (mass*hbound(q,True)+ALPHA*(hbound(r,True)-hbound(pooled))
            +B*(2*hbound(p,True)-mass*hbound(z))<(1+B)*hbound(m))

def row_job(row):
    return checkrow(row)

def exact_run():
    import os
    from concurrent.futures import ProcessPoolExecutor
    rows=load_rows()
    assert len(rows)==64
    prev=CUTOFF
    for row in rows:
        assert len(row)==13 and row[8] in ('L','H')
        assert type(row[0]) is int and type(row[1]) is int
        assert Q(row[0],TICKS)==prev
        prev=Q(row[1],TICKS)
        assert all(isinstance(x,int) for x in row[2]+row[6]+row[7]+row[9:11]+row[11]+row[12])
        assert all(isinstance(x,int) for part in row[3:6] for seq in part for x in seq)
        assert len(row[11])==len(row[12])==2
        assert len(row[3])==3 and all(len(a)==len(row[2]) for a in row[3])
    assert prev>=hbound(S,True)
    endpoints()
    print("Low entropy and old split lift PASS",flush=True)
    print("Fixed-weight iid, transfer, two-table and causal obstructions PASS",flush=True)
    fam=list(families())
    assert len(fam)==4943
    jobs=[(law,4,True) for law in fam]
    extra=[(law,n,False) for law,n in adversaries()]
    assert extra and all(any((x|y) not in f for x in f for y in f) for f,n,_ in extra)
    assert all(sum(w for x,w in f.items() if x>>i&1)<=CLAIM*sum(f.values())
               for f,n,_ in extra for i in range(n))
    # Verify the product calibration on an exact four-bit law as well.
    prodlaw={x:2**bin(x).count('1')*3**(4-bin(x).count('1')) for x in range(16)}
    jobs2=[jobs[i:i+45] for i in range(0,len(jobs),45)]
    rows.sort(key=lambda r:-len(r[4]))
    cpus=max(1,min(7,os.cpu_count() or 1))
    def work(run):
        pairs=sum(run(row_job,rows))
        assert pairs==sum(len(r[4])*(len(r[4])+1)//2 for r in rows)
        print("Integer certificate PASS | bands",len(rows),"| vertex pairs",pairs,flush=True)
        counts=sum(run(audit_batch,jobs2))
        print("Labelled n=4",len(jobs),"PASS | two-stage atoms",counts,flush=True)
        extra_atoms=sum(run(audit_batch,[[j] for j in extra]))
        print("Nonclosed adversaries",len(extra),"PASS | two-stage atoms",extra_atoms,flush=True)
    if cpus>1:
        try:
            pool=ProcessPoolExecutor(max_workers=cpus)
        except (OSError,NotImplementedError):
            work(map)
        else:
            with pool:work(pool.map)
    else:
        work(map)
    law={(x,y):i*j for x,i in prodlaw.items() for y,j in prodlaw.items()}
    t=layer(law,4)
    r=layer(t.cross,4)
    for w,q in [(t.receipt,Q(9,25)),(t.union,Q(9,20)),(r.union,Q(27,55))]:
        assert len(w)==16
        N=sum(w.values())
        for k,m in w.items():
            v=bin(k).count('1')
            assert Q(m,N)==q**(4-v)*(1-q)**v
    print("Product, label replay and full-word checks PASS")
    print("Exact proof PASS | C_6 >=",CLAIM," >",CLAIM.numerator*10**10//CLAIM.denominator/10**10)


if __name__=="__main__":
    exact_run()
