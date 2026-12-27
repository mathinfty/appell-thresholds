"""Offline exact checks for thresholds.tex.

Python 3.10+, standard library only. All assertions use integers or rational
numbers. Floating arithmetic proposes witnesses and prints summaries. The decisive
root and coefficient checks use integer or rational operations.
"""
from fractions import Fraction as F
from math import comb, factorial, lcm
from random import Random
from decimal import Decimal, localcontext


def bernoulli(kmax):
    """Normalized Taylor coefficients [z^j] K' / lambda^(j-1)."""
    lam2 = F(169, 315)
    c = [F(0), F(1)]
    for j in range(1, kmax):
        c.append((-2*c[j] - sum(c[i]*c[j-i] for i in range(1, j))/lam2)/(j+1))
    return c


def rational_constants():
    q = F(13, 50)
    re, im = 1, 0
    weight = {}
    for k in range(1, 21):
        re, im = re-im, re+im
        weight[k] = F(8*(1-re), k*2**k)
    assert [weight[k] for k in range(2, 6)] == [1, 1, F(5, 8), F(1, 4)]
    tail = sum(abs(weight[k]) for k in range(6, 21))
    assert tail == F(6662135, 33030144)
    rest = F(8, 21)*(F(1, 2**20)+F(71, 100)**21/F(29, 100))
    assert rest < F(1, 1000) and tail+rest < F(13, 64)
    assert (-F(13, 64)-F(1, 4))*F(8, 5) == -F(29, 40)
    assert 2*q >= F(24, 5)*q*q and F(6, 5)*q*q >= 4*q**3
    assert -2*q-F(87, 10)*q*q+36*q**3 < 0
    p0 = -2*q-F(87, 40)*q*q+4*q**3
    assert -3*q*q-F(1, 6)-4*q**3 > p0
    lower = 1+p0-((1-q)**(-2)-1-2*q-3*q*q-4*q**3)
    assert lower == F(253420741, 684500000) > F(37, 100)
    assert 1/(q*q*F(37, 100)) == F(250000, 6253) < 40
    print(f"Hand certificate: Re B'' >= {lower}, threshold factor {250000/6253:.10f}")

    log_lower = 2*sum(F(13, 22)**(2*j+1)/(2*j+1) for j in range(5))
    assert log_lower > F(1355, 1000)
    pi_lower = 16*(F(1, 5)-F(1, 3*5**3))-4*F(1, 239)  # Machin formula
    assert pi_lower > F(314, 100)
    A2 = F(44**2, 315)
    lam2 = F(169, 315)
    assert A2/(F(314, 100)**2+F(1355, 1000)**2) < F(29, 40)**2 < lam2
    assert A2/F(314, 100)**2 < F(4, 5)**2
    assert 2*F(29, 40)**8 + 2*F(4, 5)**8*(F(1, 3**8)+F(1, 14*3**7)) < lam2**3
    c = bernoulli(90)
    assert c[2:7] == [-1, F(23,507), F(461,507), -F(330013,428415), -F(359837,1285245)]
    assert all(abs(x) <= 1 for x in c)
    t = F(2127, 1000)
    assert 35*(t-2)*sum(t**j/factorial(j) for j in range(11)) > 9*(t+2)
    assert 4/(lam2*(t*t-4)) > F(142, 10)
    lo, hi = F(2126536837856498, 10**15), F(2126536837856499, 10**15)
    elo = sum(lo**j/factorial(j) for j in range(37))+2*lo**37/factorial(37)
    ehi = sum(hi**j/factorial(j) for j in range(37))
    assert 35*(lo-2)*elo < 9*(lo+2) and 35*(hi-2)*ehi > 9*(hi+2)
    print(f"Bernoulli pole and recurrence certificate: liminf >= {float(4/(lam2*(hi*hi-4))):.10f}")


def grid_certificate():
    q = F(31, 100)
    xy = [(F(x,100), F(y,100)) for x,y in [(35,79),(51,69),(63,55),(70,38)]]
    table = [(0,(0,0,0,0)),(70,(0,0,0,0)),(85,(92,117,57,0)),
             (93,(92,116,105,24)),(100,(81,120,116,70))]
    A = []
    for x,y in xy:
        assert x*x+y*y < F(87,100)**2 and x <= F(7,10) and y >= F(38,100)
        row = [F(0)]*41
        re, im = F(1), F(0)
        for k in range(1,42):
            re, im = x*re-y*im, x*im+y*re
            if k>=2:
                row[k-1] = 2*(x**k-re)/(k*y*y)
        assert row[1] == 1
        A.append(row)
    losses = []
    for i in range(101):
        u = F(i,100)
        for (l,va),(r,vb) in zip(table,table[1:]):
            if l <= i <= r:
                wt = [F((r-i)*a+(i-l)*b,1000*(r-l)) for a,b in zip(va,vb)]
                break
        assert min(wt) >= 0 and sum(wt) < F(2,5)
        prev, cur = F(1), u
        loss = sum(wt)
        for j in range(2,41):
            loss += abs(j*q**(j-1)*cur-sum(v*row[j] for v,row in zip(wt,A)))
            prev, cur = cur, 2*u*cur-prev
        assert loss < F(620,1000)
        losses.append(loss)
    interp = sum(j*q**(j-1)*(j-1)**4 for j in range(2,41))/80000
    tail = q**40*(41-40*q)/(1-q)**2
    tail += F(4,5)/(42*F(38,100)**2)*(F(7,10)**42/F(3,10)+F(87,100)**42/F(13,100))
    assert interp < F(1,1000) and tail < F(3,1000)
    assert 1-max(losses)-interp-tail > F(3,8)
    assert 1/(q*q*F(3,8)) == F(80000,2883) < 28
    print(f"101x39 rational grid: maximum {float(max(losses)):.10f} at i={losses.index(max(losses))}")
    print(f"Interpolation {float(interp):.10f}, tail {float(tail):.10f}, threshold factor {80000/2883:.10f}")


def scaled_trace(n, r, c, order, lift=1):
    """Integer power sums for Q after scaling the roots by d=n*den(r)*lift."""
    assert 2 <= order <= n and len(c) >= order
    B = r.denominator*lift
    # psi[k] is k! B^k * [z^k] exp(-n sum_{j>=2} c[j-1] r^(j-2) z^j/j).
    psi = [1,0]
    coef = [1,0]
    tr = [n,0]
    weights = [0,0]
    for k in range(2,order+1):
        w = c[k-1]*r**(k-2)*B**k*factorial(k-1)
        assert w.denominator == 1
        weights.append(w.numerator)
        p = -n*sum(weights[j]*comb(k-1,j-1)*psi[k-j] for j in range(2,k+1))
        psi.append(p)
        coef.append(comb(n,k)*psi[k])
        tr.append(-k*coef[k]-sum(coef[j]*tr[k-j] for j in range(1,k)))
    assert tr[2] == (n-1)*(n*B)**2
    return tr


def first_negative_hankel(tr):
    """Hankel condensation. Every division and sign test is exact."""
    prev, cur = [1]*(len(tr)+2),tr
    for k in range(2,len(tr)//2+2):
        if len(cur)<3:
            break
        row = []
        for i in range(len(cur)-2):
            num = cur[i]*cur[i+2]-cur[i+1]**2
            q, r = divmod(num,prev[i+2])
            assert r == 0
            if i == 0 and q < 0:
                return k
            row.append(q)
        prev, cur = cur,row
    return None


def negative_form(tr, scale):
    """Search in Decimal for a polynomial, then verify its negative square sum in integers."""
    degree = (len(tr)-1)//2
    with localcontext() as ctx:
        ctx.prec = 2*degree+50
        moments = [Decimal(s)/Decimal(tr[0]*scale**j) for j,s in enumerate(tr)]
        # Three-term recurrence with an independent integer verification.
        tests = [Decimal(1)]
        prev, beta = [], Decimal(0)
        for k in range(degree+1):
            rows = [sum(p*m for p,m in zip(tests,moments[i:])) for i in range(k+2)]
            norm = sum(p*m for p,m in zip(tests,rows))
            if norm < 0:
                fac = 10**(degree+25)
                v = [int((p*fac).to_integral_value())*scale**(k-j) for j,p in enumerate(tests)]
                exact = sum(p*sum(v[j]*tr[i+j] for j in range(k+1)) for i,p in enumerate(v))
                if exact >= 0:
                    raise ArithmeticError("failed to certify a negative square sum")
                return k+1
            if k == degree:
                break
            alpha = sum(p*m for p,m in zip(tests,rows[1:]))/norm
            if k:
                beta = norm/prev_norm
            nxt = [Decimal(0)]+tests
            for j,p in enumerate(tests):
                nxt[j] -= alpha*p
            for j,p in enumerate(prev):
                nxt[j] -= beta*p
            prev,tests,prev_norm = tests,nxt,norm
    return None


def nonreal_witnesses():
    for n,r,order in [(10**5,F(1,5),40),(10**6,F(3,20),56),
                      (10**6,F(7,50),72),(10**8,F(27,200),180)]:
        c = [F(0),F(1)]+[-F(1)]*(order-2)
        tr = scaled_trace(n,r,c,order)
        k = negative_form(tr,n*r.denominator)
        if order <= 72:
            assert k == first_negative_hankel(tr)
        print(f"Formal n={n} r={r} T_n/n >= {float(r**(-2)):.8f}, indefinite Hankel size {k}")
        assert k is not None
    for n,r,order in [(10**5,F(1,3),48),(10**6,F(3,10),64),(10**7,F(27,100),180)]:
        c = bernoulli(order-1)
        tr = scaled_trace(n,r,c,order,13)
        k = negative_form(tr,n*r.denominator*13)
        print(f"Bernoulli n={n} r={r} T_n/(nL^2) >= {float(r**(-2)):.8f}, indefinite Hankel size {k}")
        assert k is not None


def symbol(a, t):
    """Ordinary Taylor coefficients of exp(-t K), a[k]=[z^(k-1)] K'."""
    p = [F(1), F(0)]
    for k in range(2,len(a)):
        p.append(-t*sum(a[j]*p[k-j] for j in range(2,k+1))/k)
    return p


def mul(p,q,k):
    return sum(p[i]*q[k-i] for i in range(k+1))


def trace(coef, degree):
    tr = [F(degree)]
    for k in range(1,len(coef)):
        tr.append(-k*coef[k]-sum(coef[j]*tr[k-j] for j in range(1,k)))
    return tr


def frac_checks():
    rng = Random(6095723)
    cases = 0
    for n in range(3,18):
        for trial in range(4):
            a = [F(0),F(0),F(1)]+[F(rng.randrange(-9,10),rng.randrange(1,9)) for j in range(3,n+1)]
            s = F(rng.randrange(1,8),rng.randrange(1,8))
            t = n/s**2
            b = F(rng.randrange(1,9),rng.randrange(1,9))
            p = symbol(a,t)
            neg = symbol(a,-t)
            z = symbol(a,b)
            for k in range(1,n+1):
                assert mul(p,neg,k)==0
                W = b*sum(j*p[j]*z[k-j] for j in range(1,k+1))
                W -= t*sum(j*z[j]*p[k-j] for j in range(1,k+1))
                assert W == 0
            fac = [F(factorial(n),factorial(n-k)*n**k) for k in range(n+1)]
            J = [x*y for x,y in zip(fac,p)]
            H = [F(0)]+[x/t for x in trace(J,n)[1:]]
            assert H[1]==0 and H[2]==F(n-1,n)
            U = [F(1)]+[F(0)]*n
            rhs = [F(0)]*(n+1)
            for j in range(1,n+1):
                U = [(1-F(j-1+k,n))*U[k]+t/n*mul(H,U,k) for k in range(n-j+1)]
                for k in range(j,n+1):
                    rhs[k] += a[j]*U[k-j]
            assert H==rhs
            Q = [J[k]*s**k for k in range(n+1)]
            # Coefficient identity for K_lambda versus the time t/lambda^2.
            lam = F(2,7)
            al = [a[k]*lam**(k-2) for k in range(n+1)]
            pl = symbol(al,t)
            pp = symbol(a,t/lam**2)
            assert all(pl[k]==pp[k]*lam**k for k in range(n+1))
            for x in (F(-7,5),F(0),F(2,3),F(23,7)):
                D = [sum(Q[j]*x**(n-j-k)*F(factorial(n-j),factorial(n-j-k)*n**k)
                         for j in range(n-k+1)) for k in range(n+1)]
                for k in range(n):
                    assert x*D[k+1] == (1-F(k,n))*D[k]+sum(
                        a[j+1]*s**(j-1)*D[k+j+1] for j in range(1,n-k))
            # Exact time interpolation of the polynomial on and off the grid.
            if trial == 0:
                nodes = [t*(1+F(j,n)) for j in range(n+1)]
                values = [symbol(a,v) for v in nodes]
                for target in (-t,t/3):
                    weights = []
                    for i,v in enumerate(nodes):
                        w = F(1)
                        for j,u in enumerate(nodes):
                            if i!=j:
                                w *= (target-u)/(v-u)
                        weights.append(w)
                    assert [sum(w*p0[k] for w,p0 in zip(weights,values))
                            for k in range(n+1)] == symbol(a,target)
            cases += 1
    print(f"{cases} rational exponential, Wronskian, jet, scaling and moment recurrence cases")
    print("30 rational time-grid extrapolations")


def mixed_traces(n,t):
    # Unscaled exp(-t K(D)) x^n, roots multiplied by D.
    # K(z) = (3/4) z^2/2 - z/2 - log(1-z/2).
    d = t.denominator*2
    p = symbol([F(0),F(0),F(1)]+[F(1,2**k) for k in range(3,n+1)],t)
    coef = [p[k]*d**k*(factorial(n)//factorial(n-k)) for k in range(n+1)]
    assert all(c.denominator==1 for c in coef)
    coef = [c.numerator for c in coef]
    tr = [n]
    for k in range(1,2*n-1):
        tr.append(-(k*coef[k] if k<=n else 0)-sum(
            coef[j]*tr[k-j] for j in range(1,min(n,k-1)+1)))
    return tr


def check_simple(tr):
    """Exact sign of all leading moments by condensation. Zero pivots trigger an error."""
    prev,cur = [1]*(len(tr)+2),tr
    while len(cur)>=3:
        row = []
        for i in range(len(cur)-2):
            q,r = divmod(cur[i]*cur[i+2]-cur[i+1]**2,prev[i+2])
            assert r==0
            if i==0:
                assert q!=0
                if q<0:
                    return False
            row.append(q)
        prev,cur=cur,row
    return True


def mixed_grid():
    for n in [8,12,16,20,24]:
        for sign in [-1,1]:
            lo,hi=1,4*n
            assert check_simple(mixed_traces(n,F(1)+sign*F(1,2**hi)))
            if check_simple(mixed_traces(n,F(1)+sign*F(1,2**lo))):
                print(f"Mixed n={n:2d} sign={sign:+d} simple at 2^(-1)")
                continue
            while lo+1<hi:
                k=(lo+hi)//2
                if check_simple(mixed_traces(n,F(1)+sign*F(1,2**k))):
                    hi=k
                else:
                    lo=k
            print(f"Mixed n={n:2d} sign={sign:+d} nonreal at 2^(-{lo}), simple at 2^(-{hi})")


def dyadic_window(n,k,xnum,xbits,sign):
    """Certified enclosures for A_n,A_{n-1},A_{n-2}, at x=xnum/2^xbits.

    A_j = j![z^j] exp(x z - 3 t z^2/8) (1-z/2)^t, 
    equivalent to the mixed-law polynomial by a real shift and positive scaling.
    Time is 1+sign*2^-k with sign=+1 or -1, or the full symmetric
    interval of radius 2^-k if sign=0. All endpoints use directed rounding.
    """
    m = max(k,xbits)
    d = 1 << m
    X = xnum << (m-xbits)
    D = 1 << (m-k)
    T = d+sign*D
    rad = D if sign==0 else 0
    prev, prev2, cur = (0,0),(0,0),(1 << (2*k+6*n),)*2
    for j in range(n):
        # Coefficients times 8*d.
        c0 = 8*X+4*(j*d-T)
        c1 = -j*(4*X+6*T)
        c2 = 3*j*(j-1)*T
        a,b = cur if c0>=0 else cur[::-1]
        e,f = prev if c1>=0 else prev[::-1]
        g,h = prev2
        lo = c0*a+c1*e+c2*g
        hi = c0*b+c1*f+c2*h
        if rad:
            err = rad*(4*max(abs(a),abs(b))+6*j*max(abs(e),abs(f))
                       +3*j*(j-1)*max(abs(g),abs(h)))
            lo -= err
            hi += err
        nxt = (lo >> (m+3), -((-hi) >> (m+3)))
        prev2,prev,cur=prev,cur,nxt
    return cur,prev,prev2


def guess_points(n):
    """Float calculations only propose test points. Signs are certified separately."""
    from math import sqrt
    b = n.bit_length()//2+3
    grid = 1<<b
    def guess(x):
        prev,cur=0.,1.
        y=2*x/sqrt(3)
        for j in range(n):
            prev,cur=cur,(y*cur-sqrt(j)*prev)/sqrt(j+1)
            if abs(cur)>1e100:
                prev *= 1e-100
                cur *= 1e-100
        return cur>0
    R=int(2*sqrt(n)*grid)+1
    old=guess(-R/grid)
    pts=[]
    for j in range(-R+1,R+1):
        new=guess(j/grid)
        if new!=old:
            pts.append((2*j-1,b+1))
        old=new
    assert len(pts)==n
    return pts



def full_window(n,k,xnum,xbits):
    """Verify signs for all |t-1|<=2^-k, using the centered recurrence.

    Write A_j(t)=A_j(1)+(t-1)*B_j(t). Centers are exact dyadic integers
    in the scaling below and B_j is propagated with directed rounding.
    """
    d = 1 << xbits
    v, w, z = 1 << ((xbits+3)*n+2*k+10), 0, 0
    curr, prev, prev2 = (0,0), (0,0), (0,0)
    for j in range(n):
        c0 = 8*xnum+4*(j-1)*d
        c1 = -j*(4*xnum+6*d)
        c2 = 3*j*(j-1)*d
        base = c0*v+c1*w+c2*z
        assert base % (8*d)==0
        nxt = base >> (xbits+3)
        a,b = curr if c0>=0 else curr[::-1]
        e,f = prev if c1>=0 else prev[::-1]
        g,h = prev2
        source = d*(-4*v-6*j*w+3*j*(j-1)*z)
        err = d*(4*max(abs(a),abs(b))+6*j*max(abs(e),abs(f))+3*j*(j-1)*max(abs(g),abs(h)))
        err = -((-err) >> k)
        lo = c0*a+c1*e+c2*g+source-err
        hi = c0*b+c1*f+c2*h+source+err
        prev2, prev, curr = prev, curr, (lo >> (xbits+3), -((-hi) >> (xbits+3)))
        z, w, v = w, v, nxt
    radius = max(abs(t) for t in curr)
    return 2**k*v-radius,2**k*v+radius


def check_intervals():
    from math import sqrt,log2,ceil,e
    for n in [64,128,256,512]:
        K=ceil(n*log2(sqrt(n/(3*e))))
        pts=guess_points(n)
        for sign in (-1,1):
            k=K+1
            outer=K-4*ceil(log2(n))-8
            (u,v),(a,b),(p,q)=dyadic_window(n,outer,0,0,sign)
            assert (n-1)*min(u*p,u*q,v*p,v*q)>n*max(a*a,b*b)
            print(f"Window n={n} sign={sign:+d}: nonreal at 2^(-{outer}), "
                  f"scaled sample {sqrt(n)*2**(-outer/n):.6f}")
        # Ordered finite points with alternating signs and one further change at positive infinity.
        k=K+1
        for i,(x,b) in enumerate(pts):
            L,H=full_window(n,k,x,b)
            if (n-i)%2:
                assert H<0,(n,k,x)
            else:
                assert L>0,(n,k,x)
        print(f"Window n={n}: all simple on |t-1| <= 2^(-{k}), scaled sample {sqrt(n)*2**(-k/n):.6f}")

def isolated_tests():
    """Exact Laguerre-Jacobi recurrence and the high-coefficient obstruction."""
    for nu in range(90):
        prev,cur=[1],[1,-1-nu]
        for j in range(2,30):
            ref=[(-1)**k*comb(j,k)*factorial(nu+j)//factorial(nu+j-k) for k in range(j+1)]
            nex=cur+[0]
            for k,a in enumerate(cur):
                nex[k+1] -= (nu+2*j-1)*a
            for k,a in enumerate(prev):
                nex[k+2] -= (j-1)*(j-1+nu)*a
            assert nex==ref
            prev,cur=cur,nex
    xs=[F(3,5),F(-4,5)]
    ys=[F(1,3),F(-2,3),F(2,3)]
    zs=[F(1,2),F(1,2),F(-1,2),F(-1,2)]
    tests=0
    for roots in (xs,ys,zs):
        assert sum(x*x for x in roots)==1
        P=[F(1)]
        for x in roots:
            P=[a-x*b for a,b in zip(P+[0],[0]+P)]
        d=len(roots)
        for n,m in [(23,1),(36,2),(57,3)]:
            for sign in (-1,1):
                s=F(m)+F(sign,2**n)
                a=[F(0)]+[sum(b**j for b in roots) for j in range(1,n+1)]
                A=[F(1)]
                for j in range(1,n+1):
                    A.append(-s*sum(a[k]*A[j-k] for k in range(1,j+1))/j)
                for j in range(n,d-1,-1):
                    lead=(j-(s+1)*d)*P[d]
                    assert A[j-d]==-sum((j-(s+1)*k)*P[k]*A[j-k] for k in range(d))/lead
                coef=[A[k]*(factorial(n)//factorial(n-k)) for k in range(n+1)]
                tr=trace(coef,n)
                # A negative square of a rational polynomial certifies nonreal roots.
                # Here moments are rational, so clear all denominators with a common factor.
                common=1
                for x in tr:
                    common=lcm(common,x.denominator)
                ints=[int(x*common) for x in tr]
                size=negative_form(ints,1)
                assert size is not None
                tests+=1
    print(f"2520 rational Jacobi recurrences and {tests} mixed-sign finite-product obstructions.")

if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("The verification requires Python assertions enabled.")
    rational_constants()
    grid_certificate()
    frac_checks()
    nonreal_witnesses()
    mixed_grid()
    isolated_tests()
    check_intervals()
    print("All assertions passed.")
