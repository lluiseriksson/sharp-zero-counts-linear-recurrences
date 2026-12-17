"""Cross-checks against direct arithmetic, including intentionally false certificates."""
import json
from fractions import Fraction as Q
from hashlib import sha256
from itertools import product
from pathlib import Path
import pytest
from scripts import verify_zero_float as v


@pytest.mark.parametrize('d,count,last', [(3,6,53), (4,11,52), (5,14,44)])
def test_complete_simple_classes(d, count, last):
    f = v.bb(d)
    R = v.certify(f, *v.record(d))
    assert len(R['zeros']) == count and R['zeros'][-1] == last
    assert R['hankel'] and all(R['slopes'])
    values = v.terms(f, R['seed'], 3*R['period'])
    assert [i for i, t in enumerate(values) if not t] == R['zeros']
    for i, slope in zip(R['zeros'], R['slopes']):
        assert values[i+2*R['period']] % R['p']**2 == 2*slope*R['p'] % R['p']**2


@pytest.mark.parametrize('i', range(4))
def test_red_seed(i):
    seed,p,m,Z = v.record(4)
    seed[i] += p
    with pytest.raises(ValueError):
        v.certify(v.bb(4),seed,p,m,Z)


@pytest.mark.parametrize('mode', ['badprime','truncated','extra','offbyone','multiple'])
def test_false_certificate(mode):
    seed,p,m,Z = v.record(4)
    if mode == 'badprime':
        p = 9
    elif mode == 'truncated':
        Z.pop()
    elif mode == 'extra':
        Z.append(55)
    elif mode == 'offbyone':
        m -= 1
    else:
        seed, Z = [0]*4, list(range(m))
    with pytest.raises(ValueError):
        v.certify(v.bb(4),seed,p,m,Z)


def test_backward_shift():
    w = v.terms(v.bb(4),v.record(4)[0],29)
    assert w[25:] == [262144,0,0,0]
    assert w[0] == w[20] == 0


@pytest.mark.parametrize('d', range(3,14))
def test_general_construction(d):
    row = v.bb_lower(d)
    assert len(set(row['guaranteed_forward'])) == d*(d+1)//2-1
    if d % 2 == 0:
        assert -d-1 in row['backward_sample']


@pytest.mark.parametrize('p,fn', [(5,v.salem),(7,v.pisot)])
@pytest.mark.parametrize('k', [0,1,13,121])
def test_saturation(p,fn,k):
    f,seed,Z = fn(k)
    row = v.saturated(p,(f,seed,Z),p**3+9)
    assert row['positive_valuations']
    assert v.sieve(f,seed,p)['zeros'] == Z
    assert v.factor(f)['spectrum'] == []


@pytest.mark.parametrize('p,fn', [(5,v.salem),(7,v.pisot)])
def test_break_cluster(p,fn):
    f,seed,Z = fn(0)
    f[0] += p
    with pytest.raises(ValueError,match='cluster'):
        v.saturated(p,(f,seed,Z))


@pytest.mark.parametrize('p', [7,11,13,17,19,23])
def test_larger_orders(p):
    data = v.reversible(p, (p-1)//2, -3)
    assert data[0] == data[0][::-1]
    assert len(v.saturated(p,data)['zeros']) == p


def test_reduced_quintic():
    assert v.reduction_max() == [5,42]


@pytest.mark.parametrize('seed', [[1,2,-3,4], [1,1,1,1], [1,3,7,0], [1,0,0,0,0], [4,2,0,0,2]])
def test_horizon_generic_data(seed):
    p, fn = (5,v.salem) if len(seed)==4 else (7,v.pisot)
    f = fn(0)[0]
    row = v.sieve(f,seed,p)
    vals = v.terms(f,seed,2*row['bound']+1)
    assert [i for i,t in enumerate(vals) if t==0] == row['zeros']
    assert len(row['zeros']) <= 5


def test_normalization():
    with pytest.raises(ValueError):
        v.sieve(v.salem(0)[0],[5,10,5,0],5)


@pytest.mark.parametrize('args', [(0,0,5,1),(3,1,5,1),(9,2,9,1),(1,2,7,0)])
def test_reject_bad_lift(args):
    with pytest.raises(ValueError):
        v.hensel_digit(*args)


def test_nonzero_lift():
    assert v.hensel_digit(75,2,5,2)==1
    assert v.vp(-7**5*6,7)==5
    with pytest.raises(ValueError):
        v.vp(0,7)


@pytest.mark.parametrize('q,b,expected',[(1,1,3),(1,Q(175,527),3),(1,Q(174,527),2),
                                         (1,Q(176,527),3),(2,1,2),(2,Q(101,100),0)])
def test_four_boundary(q,b,expected):
    assert v.phase4(q,b)==expected


@pytest.mark.parametrize('q', [Q(1,2),Q(4,5),Q(99,100),1])
def test_five_boundary(q):
    h = max(Q(64,65), q+Q(1,5))
    assert v.phase5(q,h) is None
    assert v.phase5(q,h-Q(1,10000)) in (0,1)
    assert v.phase5(q,h+Q(1,10000)) is None
    assert all(v.value5(q,h,n) >= 0 for n in range(125))


def test_critical_transient():
    assert v.phase5(1,1)==1
    assert all(v.value5(1,1,n)>0 for n in range(2,120))


@pytest.mark.parametrize('q,a,n', [(Q(101,100),2,82),(Q(101,100),3,116),(Q(3,2),2,7)])
def test_long_delay(q,a,n):
    assert v.phase5(q,a)==n
    assert all(v.value5(q,a,i)>=0 for i in range(n))
    assert v.value5(q,a,n)<0


def test_harmonic_sos():
    for n in range(121):
        x = v.cosq(n)
        assert 25*v.cosq(2*n)-60*x+43==2*(5*x-3)**2
    assert v.harmonic(1,43) is None
    assert v.harmonic(1,Q(4299,100))==1
    assert v.harmonic(Q(101,100),50)==21


@pytest.mark.parametrize('f,D', [([1,0,0,0,1],[2,4]),([0,0,-1,0,1],[2]),([1,-4,6,-4,1],[]),
    ([1,-1,2,-1,1],[2,3,12]),([25,-25,15,-5,1],[5,10]),([2,-4,6,-4,1],[8])])
def test_exact_spectrum(f,D):
    row = v.factor(f)
    assert row['spectrum']==D
    r = row['cofactor']
    for m,e in row['exponents'].items():
        for _ in range(e):
            r = v.mul(r,v.cyclo(int(m)))
    assert r == row['resultant']


def test_all_spectra():
    data = v.spectra()['examples']
    assert [len(data[str(i)]) for i in (4,5)] == [24,30]
    for d in (4,5):
        allowed = {tuple(r['spectrum']) for r in data[str(d)]}
        for c in product((-1,0,1), repeat=d):
            assert tuple(v.factor([*c,1])['spectrum']) in allowed


def test_float_traps():
    assert v.audit('a=1.5\nb=2/3\nc=float(2)') == (1,1,1)
    assert v.audit(Path(v.__file__).read_text()) == (0,0,0)


def test_manifest():
    data = json.loads((v.OUT/'MANIFEST.json').read_text())
    assert len(data)==5
    for name,h in data.items():
        assert sha256((v.OUT/name).read_bytes()).hexdigest()==h


def distinct_powers(f, m):
    """Trace Hankel rank, independent of cyclotomic factor extraction."""
    d = len(f)-1
    B = v.mpow(v.companion(f), m)
    cur = v.mpow(B,0)
    moments = []
    for _ in range(2*d-1):
        moments.append(sum(cur[i][i] for i in range(d)))
        cur = [[sum(x*y for x,y in zip(row,col)) for col in zip(*B)] for row in cur]
    return next(k for k in range(d,0,-1) if v.det([moments[j:j+k] for j in range(k)]))


@pytest.mark.parametrize('d,ordinary,degenerate', [(4,(246,0),(48,6)), (5,(1294,10),(180,16))])
def test_height_cone_rank(d,ordinary,degenerate):
    counts = [[0,0],[0,0]]
    for c in product(range(-2,3), repeat=d):
        if not c[0] or abs(c[-1])>1:
            continue
        f = [*c,1]
        k = distinct_powers(f,1)
        counts[distinct_powers(f,120)<k][k<d] += 1
    assert list(map(tuple,counts)) == [ordinary,degenerate]
    entries = json.loads(v.OUT.joinpath('cone.json').read_text())[str(d)]
    assert [entries[0]['simple'],entries[0]['repeated']] == counts[0]
    assert [sum(r[key] for r in entries[1:]) for key in ('simple','repeated')] == counts[1]
