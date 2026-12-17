"""Reproduce the exact arithmetic in the paper. Polynomial lists are ascending."""
import ast
import json
import sys
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations, product
from math import comb, gcd, isqrt
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT.joinpath('certificates')
ORDERS = (2, 3, 4, 5, 6, 8, 10, 12)


def require(ok, message):
    if not ok:
        raise ValueError(message)


def audit(source):
    nodes = list(ast.walk(ast.parse(source)))
    return (sum(isinstance(n, ast.Constant) and isinstance(n.value, (float, complex)) for n in nodes),
            sum(isinstance(n, ast.Div) for n in nodes),
            sum(isinstance(n, ast.Call) and getattr(n.func, 'id', '') in ('float', 'complex')
                for n in nodes))


def prime(p):
    return type(p) is int and p >= 2 and all(p % i for i in range(2, isqrt(p) + 1))


def vp(x, p):
    require(prime(p) and type(x) is int and x != 0, 'finite valuation needs nonzero integer and prime')
    e = 0
    while x % p == 0:
        e += 1
        x //= p
    return e


def terms(f, seed, length):
    require(len(f) == len(seed)+1 and f[-1] == 1, 'monic annihilator and matching seed required')
    v = list(seed)
    while len(v) < length:
        v.append(-sum(a*b for a, b in zip(f, v[-len(seed):])))
    return v[:length]


def det(rows):
    a = [list(row) for row in rows]
    n = len(a)
    sign = prev = 1
    for j in range(n-1):
        if not a[j][j]:
            k = next((i for i in range(j+1, n) if a[i][j]), None)
            if k is None:
                return 0
            a[k], a[j] = a[j], a[k]
            sign *= -1
        for i in range(j+1, n):
            for k in range(j+1, n):
                x = a[i][k]*a[j][j]-a[i][j]*a[j][k]
                require(x % prev == 0, 'Bareiss division')
                a[i][k] = x // prev
        prev = a[j][j]
    return sign*a[-1][-1]


def companion(f):
    d = len(f)-1
    require(d > 0 and f[-1] == 1, 'companion')
    return [[int(j == i+1) for j in range(d)] for i in range(d-1)] + [[-x for x in f[:-1]]]


def mpow(a, n, modulus=None):
    require(n >= 0, 'negative power')
    def mm(b, c):
        def dot(u, v):
            s = sum(x*y for x, y in zip(u, v))
            return s if modulus is None else s % modulus
        return [[dot(row, col) for col in zip(*c)] for row in b]
    t = [[int(i == j) for j in range(len(a))] for i in range(len(a))]
    while n:
        if n % 2:
            t = mm(t, a)
        a = mm(a, a)
        n //= 2
    return t


def mul(f, g):
    t = [0]*(len(f)+len(g)-1)
    for i, a in enumerate(f):
        for j, b in enumerate(g):
            t[i+j] += a*b
    return t


def divide(f, g):
    require(g[-1] == 1, 'monic divisor')
    r = list(f)
    q = [0]*max(0, len(f)-len(g)+1)
    for i in reversed(range(len(q))):
        q[i] = r[i+len(g)-1]
        for j, b in enumerate(g):
            r[i+j] -= q[i]*b
    return q, r[:len(g)-1]


def cyclo(m):
    require(m > 0, 'cyclotomic order')
    f = [-1]+[0]*(m-1)+[1]
    for i in range(1, m):
        if m % i == 0:
            f, r = divide(f, cyclo(i))
            require(not any(r), 'cyclotomic division')
    return f


PHI = {m: cyclo(m) for m in (1, *ORDERS)}


def resultant(f, g):
    m, n = len(f)-1, len(g)-1
    return det([[0]*i+h[::-1]+[0]*(k-i-1) for h, k in ((f, n), (g, m)) for i in range(k)])


def ratio(f):
    # Interpolate Res_X(f(X), f(TX)) at 0,...,d^2 by forward differences.
    d = len(f)-1
    v = [resultant(f, [a*t**i for i, a in enumerate(f)]) for t in range(d*d+1)]
    poly, basis, fact = [0]*len(v), [1], 1
    for j in range(len(v)):
        q, rem = divmod(v[0], fact)
        require(not rem, 'nonintegral Newton coefficient')
        for i, b in enumerate(basis):
            poly[i] += q*b
        basis = mul(basis, [-j, 1])
        fact *= j+1
        v = [y-x for x, y in zip(v, v[1:])]
    return poly


def factor(f):
    require(1 <= len(f)-1 <= 5 and f[-1] and any(f), 'degree 1 through 5')
    g = list(f)
    while not g[0]:
        g.pop(0)
    r = ratio(g) if len(g) > 1 else [1]
    q = r
    exps = {}
    for m, phi in PHI.items():
        while len(q) >= len(phi):
            t, rem = divide(q, phi)
            if any(rem):
                break
            q = t
            exps[str(m)] = exps.get(str(m), 0)+1
    return dict(polynomial=f, resultant=r, exponents=exps, cofactor=q,
                spectrum=[int(m) for m in exps if m != '1'])


def stable():
    # Order of the difference group is m. Translate the support to contain 0.
    ans = {k: {} for k in range(2, 6)}
    for m in range(2, 121):
        if 120 % m:
            continue
        orders = [m//gcd(i, m) for i in range(m)]
        C = [i for i in range(1, m) if orders[i] in ORDERS]
        units = [i for i in range(1, m) if gcd(i, m) == 1]
        for k in ans:
            for x in combinations(C, k-1):
                if gcd(m, *x) != 1:
                    continue
                A = {0, *x}
                D = tuple(sorted({orders[i-j] for i in A for j in A if i != j}))
                if set(D) <= set(ORDERS) and all(any({(u*i+y) % m for i in A} == A
                                                     for y in A) for u in units):
                    ans[k].setdefault(D, (m, sorted(A)))
    return ans


def support_poly(m, A):
    # Clear the translation stabilizer, then multiply roots by the conjugate sum.
    if m == 12 and A == [0, 1, 4, 7, 8]:
        return mul([-1, 0, 0, 1], [1, 0, 1])
    h = sum({(a+i) % m for i in A} == set(A) for a in A)
    m //= h
    A = sorted({a % m for a in A})
    phi = cyclo(m)
    coeff = [[1]]
    for a in A:
        root = [0]*m
        for b in A:
            root[(a-b) % m] -= 1
        coeff = [[0]]+coeff
        for i in range(len(coeff)-1):
            prod = mul(coeff[i+1], root)
            v = coeff[i]+[0]*(len(prod)-len(coeff[i]))
            for j, t in enumerate(prod):
                v[j] += t
            coeff[i] = divide(v, phi)[1]
    f = [0]*(h*(len(coeff)-1)+1)
    for i, row in enumerate(coeff):
        require(not any(row[1:]), 'rational normalization')
        f[i*h] = row[0]
    require(f[0], 'vanishing sum')
    return f


def spectra():
    A = stable()
    blocks = {}
    for k, table in A.items():
        for D, (m, S) in table.items():
            f = support_poly(m, S)
            require(factor(f)['spectrum'] == list(D), 'stable spectrum')
            blocks[k, D] = f
    for m, t, n in [(8, 4, 2), (10, 5, 5), (12, 4, 1)]:
        blocks[4, (m,)] = [n, -2*n, n+t, -t, 1]
    certs = {}
    for d in (4, 5):
        cases = {(): [1]}
        for (k, D), f in blocks.items():
            if k <= d:
                cases.setdefault(D, f)
            for (j, E), g in blocks.items():
                if j+k <= d:
                    cases.setdefault(tuple(sorted(set(D+E))), mul(f, [b*17**(j-i) for i, b in enumerate(g)]))
        certs[str(d)] = []
        for D, f in sorted(cases.items()):
            while len(f) < d+1:
                f = mul(f, [-100-len(f), 1])
            row = factor(f)
            require(row['spectrum'] == list(D) and row['exponents']['1'] == d, 'realization')
            certs[str(d)].append(row)
    return dict(supports=[dict(k=k, spectrum=D, m=m, support=S, polynomial=blocks[k, D])
                          for k, table in A.items() for D, (m, S) in table.items()],
                examples=certs, cyclotomics=PHI)


def record(d):
    return {3: ([1, 0, 0], 163, 162, [1, 2, 5, 7, 14, 53]),
            4: ([0, -9, -24, -44], 139, 138, [0, 20, 26, 27, 28, 31, 32, 34, 36, 43, 52]),
            5: ([1, 0, 0, 0, 0], 1811, 905, [1, 2, 3, 4, 7, 8, 9, 11, 13, 14, 19, 22, 33, 44])}[d]


def bb(d):
    return [(-2)**d//2]+[(-2)**i for i in reversed(range(d))]


def hensel_digit(value, slope, p, k):
    require(prime(p) and k >= 1 and value % p**k == 0 and slope % p, 'singular or invalid lift')
    return (-value//p**k * pow(slope, -1, p)) % p


def certify(f, seed, p, m, Z):
    d = len(seed)
    require(prime(p) and p > 2 and m > 0, 'odd prime and positive stride')
    C = companion(f)
    B = mpow(C, m, p*p)
    I = mpow(C, 0)
    require([[x % p for x in row] for row in B] == I, 'period matrix')
    v = terms(f, seed, 2*m+2*d)
    require([i for i in range(m) if not v[i] % p] == Z, 'residue support')
    require(all(v[i] == 0 for i in Z), 'failed zero')
    slopes = [v[i+m]//p % p for i in Z]
    require(all(slopes), 'multiple residue')
    H = det([v[i:i+d] for i in range(d)])
    F = factor(f)
    require(H and not F['spectrum'] and F['exponents']['1'] == d, 'minimal and simple')
    return dict(seed=seed, p=p, period=m, zeros=Z, slopes=slopes, matrix_mod_p2=B, hankel=H, **F)


def shift(f):
    return [sum(c*comb(i, j) for i, c in enumerate(f) if i >= j) for j in range(len(f))]


def salem(k):
    a = 14+25*k
    return [1, -a, 1, -a, 1], [0, 0, 1, 0], [0, 1, 3, 5, 6]


def pisot(k):
    e = 180+245*k
    a, b = e*e//5, 24*e-5
    return [-1, e, -24, b, -a, 1], [0, -b, 0, e, 0], [0, 2, 4, 5, 7]


def reversible(p, t, h):
    require(prime(p) and p >= 7 and (2*t+1) % p == 0, 'reciprocal parameters')
    d = p-1
    a = d-p*t
    r = (a*a-comb(d, 2)+p*t*(d-2))//(p*p)
    f = [0]*(d+1)
    for i, v in [(0, 1), (1, p*t), (2, p*p*r)]:
        for j in range(d-2*i+1):
            f[i+j] += v*comb(d-2*i, j)*(-1)**j
    f[d//2] += h*p*p
    require(f[1] == -a and f[2] == a*a, 'second coefficient')
    return f, [0, -a, -1]+[0]*(d-3), [0, *range(3, p+1), p+3]


def reduction_max():
    best, count = 0, 0
    for x in product(range(7), repeat=4):
        # x_0+...+X^4+2(X^7-X)
        a = [*x, 1, 0, 0, 2]
        a[1] -= 2
        score = sum(next(k for k in range(5) if
                         sum(a[j]*comb(j, k)*i**(j-k) for j in range(k, 8)) % 7)
                    for i in range(7))
        if score > best:
            best, count = score, 0
        count += int(score == best)
    return [best, count]


def saturated(p, data, length=100):
    f, seed, Z = data
    d = len(seed)
    g = shift(f)
    width = 3 if p == 7 and d == 5 else 2
    require(prime(p) and d in (p-1, p-2) and len(Z) == (5 if d == 5 else p), 'dimension')
    require(all(g[i] % p**(1+int(i < d-width)) == 0 for i in range(d)), 'cluster')
    if d == 5:
        require(p == 7 and 24*g[2] % 49 == 14, 'exceptional coefficient')
    v = terms(f, seed, max(length, max(Z)+1))
    require([i for i, x in enumerate(v) if not x] == Z, 'sample support')
    require(any(x % p for x in seed), 'primitive')
    profile = []
    for i, x in enumerate(v):
        if i not in Z:
            val = sum(vp(i-z, p) for z in Z)
            require(vp(x, p) == val, 'valuation law')
            if val:
                profile.append([i, val])
    return dict(p=p, polynomial=f, seed=seed, zeros=Z, shifted=g, positive_valuations=profile)


def cosnum(n, a=3, b=4):
    x, y = 1, 0
    for _ in range(abs(n)):
        x, y = a*x-b*y, b*x+a*y
    return x


def cosq(n, w=False):
    return Q(cosnum(n, 5, 12), 13**abs(n)) if w else Q(cosnum(n), 5**abs(n))


def phase4(q, b):
    require(type(q) in (int, Q) and type(b) in (int, Q) and q > 0 and b > 0, 'parameters')
    return next(i for i in range(5) if q**i*cosq(i) < b*cosq(2*i))


def value5(q, a, n):
    return a-q**n*cosq(n-1)-Q(1, 5)**n*cosq(n-1, True)


def phase5(q, a):
    require(type(q) in (int, Q) and type(a) in (int, Q) and q > 0, 'parameters')
    if q <= 1:
        return next((i for i in range(2) if value5(q, a, i) < 0), None)
    if a < Q(6, 5):
        return next(i for i in range(2) if value5(q, a, i) < 0)
    # Exact least exponent in a geometric majorant.
    N = 0
    while 3*q**N <= 5*(a+1):
        N += 1
    return next(i for i in range(N+7) if value5(q, a, i) < 0)


def horizon(f, seed):
    """Use only on the two irreducible families proved in Section 4."""
    d = len(seed)
    require(f[-1] == 1 and len(f) == d+1 and any(seed), 'horizon data')
    B = mul(f[::-1], seed)[:d]
    R = 1+max(map(abs, f[:-1]))
    L = sum(abs(a)*R**(d-1-i) for i, a in enumerate(B))
    return ((d-1)*L**d*(2*R)**(d*(d-1)//2)).bit_length()-1


def modular_term(f, seed, n, modulus):
    row = mpow(companion(f), n, modulus)[0]
    s = sum(x*y for x, y in zip(row, seed))
    return s if modulus is None else s % modulus


def sieve(f, seed, p):
    require((p == 5 and len(seed) == 4) or (p == 7 and len(seed) == 5), 'family prime')
    if p == 5:
        a = -f[3]
        require(a >= 14 and f == salem((a-14)//25)[0], 'Salem parameters')
    else:
        require(f[1] >= 180 and f == pisot((f[1]-180)//245)[0], 'Pisot parameters')
    require(any(x % p for x in seed), 'normalize seed first')
    N = horizon(f, seed)
    modulus, k, roots, tree = 1, 0, [0], []
    while modulus <= N:
        row = []
        for r in roots:
            v = modular_term(f, seed, r, modulus*p)
            if k:
                slope = (modular_term(f, seed, r+modulus, modulus*p)-v)//modulus % p
                if slope:
                    digits = [hensel_digit(v, slope, p, k)]
                else:
                    digits = range(p) if v == 0 else []
            else:
                digits = range(p)
            for i in digits:
                t = r+modulus*i
                if t <= N and not modular_term(f, seed, t, modulus*p):
                    row.append(t)
        k += 1
        modulus *= p
        roots = sorted(row)
        tree.append(roots)
    zeros = [r for r in roots if modular_term(f, seed, r, None) == 0]
    return dict(bound=N, precision=k, residues=tree, zeros=zeros)


def harmonic(q, a):
    require(type(q) in (int, Q) and type(a) in (int, Q) and q > 0, 'parameters')
    def term(n):
        return a+q**n*(25*cosq(2*n)-60*cosq(n))
    if q <= 1:
        return next((i for i in range(2) if term(i) < 0), None)
    N = 0
    while 35*q**N <= a:
        N += 1
    return next(i for i in range(N+7) if term(i) < 0)


def bb_lower(d):
    require(d >= 3, 'dimension')
    gaps = [j*d+r for j in range(d-1) for r in range(j+1, d)]
    middle = [(2*d+1)*i for i in range(1, d)]
    Z = sorted(gaps+middle)
    v = terms(bb(d), [1]+[0]*(d-1), Z[-1]+1)
    require(all(v[i] == 0 for i in Z), 'forward lower bound')
    w = [1]+[2]*d
    for _ in range(4*d*d):
        w.append(w[-1]+2*(-1)**(d-1)*w[-d-1])
    back = [-j for j, t in enumerate(w) if not t]
    require(d % 2 or -d-1 in back, 'backward zero')
    return dict(d=d, guaranteed_forward=Z, backward_sample=back)


def census(d, H, trace):
    """Monic box with nonzero constant. The sign of the trace is immaterial."""
    require(d in (4, 5) and 0 <= trace <= H, 'cone')
    counts = {}
    for c in product(range(-H, H+1), repeat=d):
        if not c[0] or abs(c[-1]) > trace:
            continue
        r = factor([*c, 1])
        key = tuple(r['spectrum'])
        counts.setdefault(key, [0, 0])[int(r['exponents']['1'] != d)] += 1
    return [dict(spectrum=D, simple=v[0], repeated=v[1]) for D,v in sorted(counts.items())]


def build():
    asts = audit(Path(__file__).read_text())
    require(asts == (0, 0, 0), 'AST')
    rows = [certify(bb(d), *record(d)) for d in (3, 4, 5)]
    families = [saturated(p, fn(k)) for p, fn in [(5, salem), (7, pisot)] for k in range(3)]
    for row in families:
        row['sieve'] = sieve(row['polynomial'], row['seed'], row['p'])
        require(row['sieve']['zeros'] == row['zeros'], 'horizon disagreement')
    families.extend(saturated(p, reversible(p, (p-1)//2, 1)) for p in (7, 11, 13, 17))
    phases = [dict(q=str(q), a=str(a), first=phase5(q, a))
              for q in (Q(1, 2), 1, Q(101, 100), Q(3, 2))
              for a in (Q(0), Q(1), Q(6, 5), Q(2), Q(3))]
    red = reduction_max()
    require(red[0] == 5, 'quintic cap')
    cone = {str(d): census(d, 2, 1) for d in (4, 5)}
    return {'cone': cone, 'records': dict(exact=rows, lower=[bb_lower(i) for i in range(3, 13)]), 'families': dict(examples=families, quintic_max_count=red),
            'spectra': spectra(), 'phases': dict(order5=phases,
            harmonic=[[str(q), str(a), harmonic(q, a)] for q in (Q(1, 2), 1, Q(101, 100)) for a in (35, 43, 50)],
            order4=[[str(q), str(b), phase4(q, b)] for q in (1, 2) for b in (Q(1, 4), 1, 2)],
            cosine=[cosnum(i) for i in range(9)])}


def encode(obj):
    return (json.dumps(obj, sort_keys=True, indent=2)+'\n').encode()


def main(check):
    payload = {name+'.json': encode(data) for name, data in build().items()}
    payload['MANIFEST.json'] = encode({name: sha256(data).hexdigest() for name, data in payload.items()})
    OUT.mkdir(exist_ok=True)
    for name, data in payload.items():
        if check:
            require(OUT.joinpath(name).read_bytes() == data, 'stale '+name)
        else:
            OUT.joinpath(name).write_bytes(data)
    print('AST_AUDIT=(0,0,0)')
    print('Verified', len(payload)-1, 'certificates')


if __name__ == '__main__':
    require(sys.argv[1:] in ([], ['--check']), 'usage: verify_zero_float.py [--check]')
    main('--check' in sys.argv)
