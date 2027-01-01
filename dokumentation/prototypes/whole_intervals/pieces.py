# Prototype of PLAN.md, "Whole intervals": into how many pieces an interval must be cut to prove something of a function on all of it.
# plain: the operations on intervals. derivative: F(m) + F'(piece) (x - m), m the middle. slope: F(m) + S (x - m), where S holds
# (F x - F m) / (x - m) for all x of the piece. Floating point, rounded outwards but for sin and cos: for counting, not for proving.
from math import *
up=lambda x:nextafter(x,inf); dn=lambda x:nextafter(x,-inf)
class I:
    __slots__=('l','h')
    def __init__(s,l,h=None): s.l=l; s.h=l if h is None else h
    def __add__(a,b): b=i(b); return I(dn(a.l+b.l),up(a.h+b.h))
    __radd__=__add__
    def __neg__(a): return I(-a.h,-a.l)
    def __sub__(a,b): return a+(-i(b))
    def __rsub__(a,b): return i(b)-a
    def __mul__(a,b):
        b=i(b); p=[x*y for x in(a.l,a.h) for y in(b.l,b.h)]; return I(dn(min(p)),up(max(p)))
    __rmul__=__mul__
    def inv(a):
        if a.l<=0<=a.h: raise ZeroDivisionError
        return I(dn(1/a.h),up(1/a.l))
    def __truediv__(a,b): return a*i(b).inv()
def i(x): return x if isinstance(x,I) else I(x)
def cosi(a):
    if a.h-a.l>=2*pi: return I(-1,1)
    k0=ceil(a.l/pi); v=[cos(a.l),cos(a.h)]+[(-1)**(k%2) for k in range(k0,floor(a.h/pi)+1)]
    return I(max(-1,dn(min(v))),min(1,up(max(v))))
def sini(a): return cosi(a-pi/2)
def sqr(a):
    m=0 if a.l<=0<=a.h else min(a.l*a.l,a.h*a.h); return I(m,up(max(a.l*a.l,a.h*a.h)))
def sqrti(a): return I(sqrt(max(0,a.l)),up(sqrt(a.h)))
def mn(a,b): return I(min(a.l,b.l),min(a.h,b.h))
def mx(a,b): return -mn(-a,-b)
class D:
    def __init__(s,v,d): s.v=i(v); s.d=i(d)
    def __add__(a,b): b=dd(b); return D(a.v+b.v,a.d+b.d)
    __radd__=__add__
    def __neg__(a): return D(-a.v,-a.d)
    def __sub__(a,b): return a+(-dd(b))
    def __rsub__(a,b): return dd(b)-a
    def __mul__(a,b): b=dd(b); return D(a.v*b.v,a.d*b.v+a.v*b.d)
    __rmul__=__mul__
    def __truediv__(a,b): b=dd(b); q=a.v/b.v; return D(q,(a.d-q*b.d)/b.v)
def dd(x): return x if isinstance(x,D) else D(x,0)
class Pl: cos=staticmethod(cosi);sin=staticmethod(sini);sqrt=staticmethod(sqrti);mn=staticmethod(lambda a,b:mn(i(a),i(b)));mx=staticmethod(lambda a,b:mx(i(a),i(b)));sq=staticmethod(sqr)
def hull(a,b): return I(min(a.l,b.l),max(a.h,b.h))
class Du:
    cos=staticmethod(lambda a:D(cosi(a.v),-(sini(a.v)*a.d)));sin=staticmethod(lambda a:D(sini(a.v),cosi(a.v)*a.d))
    sq=staticmethod(lambda a:D(sqr(a.v),2*a.v*a.d))
    @staticmethod
    def sqrt(a): r=sqrti(a.v); return D(r,a.d/(2*r))
    @staticmethod
    def mn(a,b):
        a=dd(a);b=dd(b); d=a.d if a.v.h<b.v.l else b.d if b.v.h<a.v.l else hull(a.d,b.d); return D(mn(a.v,b.v),d)
    @staticmethod
    def mx(a,b): return -Du.mn(-dd(a),-dd(b))
class S: # value on the piece, value in the middle, slope
    def __init__(s,v,c,d): s.v=i(v); s.c=i(c); s.d=i(d)
    def __add__(a,b): b=ss(b); return S(a.v+b.v,a.c+b.c,a.d+b.d)
    __radd__=__add__
    def __neg__(a): return S(-a.v,-a.c,-a.d)
    def __sub__(a,b): return a+(-ss(b))
    def __rsub__(a,b): return ss(b)-a
    def __mul__(a,b): b=ss(b); return S(a.v*b.v,a.c*b.c,a.d*b.v+a.c*b.d)
    __rmul__=__mul__
    def __truediv__(a,b): b=ss(b); q=a.c/b.c; return S(a.v/b.v,q,(a.d-q*b.d)/b.v)
def ss(x): return x if isinstance(x,S) else S(x,x,0)
class Sl:
    cos=staticmethod(lambda a:S(cosi(a.v),cosi(a.c),-(sini(a.v)*a.d)));sin=staticmethod(lambda a:S(sini(a.v),sini(a.c),cosi(a.v)*a.d))
    sq=staticmethod(lambda a:S(sqr(a.v),sqr(a.c),(a.v+a.c)*a.d))
    @staticmethod
    def sqrt(a): r,q=sqrti(a.v),sqrti(a.c); return S(r,q,a.d/(r+q))
    @staticmethod
    def mn(a,b):
        a=ss(a);b=ss(b); d=a.d if a.v.h<b.v.l else b.d if b.v.h<a.v.l else hull(a.d,b.d); return S(mn(a.v,b.v),mn(a.c,b.c),d)
    @staticmethod
    def mx(a,b): return -Sl.mn(-ss(a),-ss(b))
def close(f,X,m): z=f.c+f.d*(X-m); return I(max(z.l,f.v.l),min(z.h,f.v.h))
C=(1,2.8);R=.5
def gap(M,px,py,qx,qy):
    dx=qx-px;dy=qy-py
    t=M.mx(0,M.mn(1,((C[0]-px)*dx+(C[1]-py)*dy)/(M.sq(dx)+M.sq(dy))))
    return M.sqrt(M.sq(px+t*dx-C[0])+M.sq(py+t*dy-C[1]))-R
def clr(M,a,b,z):
    ex,ey=3*M.cos(a),3*M.sin(a); hx,hy=ex+2*M.cos(a+b),ey+2*M.sin(a+b)
    return M.mn(gap(M,z,z,ex,ey),gap(M,ex,ey,hx,hy))
def plain(A,B,l,h):
    t=I(l,h); return clr(Pl,A[0]+t*(B[0]-A[0]),A[1]+t*(B[1]-A[1]),i(0.))
def slope(A,B,l,h):
    m=(l+h)/2; t=S(I(l,h),m,1); return close(clr(Sl,A[0]+t*(B[0]-A[0]),A[1]+t*(B[1]-A[1]),ss(0.)),I(l,h),m)
def derivative(A,B,l,h):
    m=(l+h)/2; y=plain(A,B,m,m); t=D(I(l,h),1)
    f=clr(Du,A[0]+t*(B[0]-A[0]),A[1]+t*(B[1]-A[1]),dd(0.)); z=y+f.d*(I(l,h)-m); return I(max(z.l,f.v.l),min(z.h,f.v.h))
def pieces(f,A,B,D0,tol,l=0.,h=1.):
    global runs; runs+=1
    try: v=f(A,B,l,h)
    except ZeroDivisionError: v=I(-inf,inf)
    if v.l>D0: return 1
    if v.h<D0+tol: return None
    if h-l<1e-9: return None
    m=(l+h)/2; a=pieces(f,A,B,D0,tol,l,m)
    if a is None: return None
    b=pieces(f,A,B,D0,tol,m,h); return None if b is None else a+b
A=(0,pi/2)
print("the clearance of the arm is above D on its way: pieces, runs of F")
for name,B in (("-202.6, -90",(radians(157.38013505196)-2*pi,-pi/2)),("-270, 90",(pi/2-2*pi,pi/2))):
    for D0 in (0,.49):
        o=[]
        for f in (plain,derivative,slope): runs=0; p=pieces(f,A,B,D0,1e-4); o.append((f.__name__,p,runs))
        print(" to",name,"D =",D0,o)
print("the maximum of a function to eps: runs of F")
import heapq
def maxi(f,l,h,eps):
    n=0;best=-inf;q=[]
    def ev(l,h):
        nonlocal n,best; n+=1; up,at=f(l,h); best=max(best,at); return up
    heapq.heappush(q,(-ev(l,h),l,h))
    while -q[0][0]-best>eps and n<300000:
        _,l,h=heapq.heappop(q); m=(l+h)/2
        for a,b in((l,m),(m,h)): heapq.heappush(q,(-ev(a,b),a,b))
    return n if n<300000 else "more than 300000"
def fp(g):
    return lambda l,h:(g(I(l,h),Pl).h,g(I((l+h)/2),Pl).l)
def fd(g):
    def f(l,h):
        X=I(l,h); m=(l+h)/2; v=g(D(X,1),Du); y=g(D(m,0),Du).v; return min((y+v.d*(X-m)).h,v.v.h),y.l
    return f
def fs(g):
    def f(l,h):
        X=I(l,h); m=(l+h)/2; v=g(S(X,m,1),Sl); return close(v,X,m).h,v.c.l
    return f
gs={"x (1 - x) on [0, 1]":(lambda x,M:x*(1-x),0,1),"x cos x on [0, 3]":(lambda x,M:x*M.cos(x),0,3),"sin x + sin 3x / 2 on [0, 6]":(lambda x,M:M.sin(x)+M.sin(3*x)*.5,0,6),
    "min x (1 - x) on [0, 1]":(lambda x,M:M.mn(x,1-x),0,1)}
for k,(g,l,h) in gs.items():
    for eps in (1e-3,1e-6,1e-9): print(" %-30s %.0e  plain %s, derivative %s, slope %s"%(k,eps,*(maxi(f(g),l,h,eps) for f in (fp,fd,fs))))
