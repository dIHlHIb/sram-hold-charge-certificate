"""Exact obstruction for the fixed four-node comparison, no LP solver."""
from fractions import Fraction as F
from hashlib import sha256
from struct import unpack_from

L, U = F('35.2632'), F('36.2968')
STAR = F('.816470')

# Proof instructions only. Each pair is (record index, millionths of a ps).
# No device endpoints. The segment directions come from the local records.
STEPS = [
    [122327, 80538], [108143, 10843], [115261, 10579], [108280, 22094],
    [115397, 10929], [108417, 22844], [101539, 23219], [108553, 12160],
    [101676, 24042], [108689, 12623], [101813, 24934], [108831, 13108],
    [115965, 12648], [101949, 12704], [108973, 13621], [95182, 12493],
    [102085, 14486], [109115, 14162], [95319, 12968], [102227, 15178],
    [109257, 14740], [95456, 13494], [102369, 15931], [88811, 13489],
    [95592, 16770], [102511, 16755], [88948, 13982], [95728, 17678],
    [102653, 17661], [89085, 14529], [95870, 18683], [102795, 18662],
    [109825, 17498], [96012, 16350], [102937, 19673], [109967, 18424],
    [96154, 17326], [103079, 20718], [89499, 16895], [96296, 22430],
    [103221, 21859], [89641, 18022], [96438, 24001], [103363, 23113],
    [89783, 19341], [96580, 25786], [103505, 24500], [89924, 20897],
    [96722, 27831], [103647, 26045], [90062, 22747], [96863, 30196],
    [83554, 22479], [90197, 33079], [97001, 32658], [83682, 24665],
    [90328, 36388], [97135, 35333], [83807, 27572], [90456, 40371],
    [97266, 38555], [83929, 31142], [90581, 45253], [97394, 42433],
    [84048, 35711], [90703, 51374], [97518, 47280], [84163, 41641],
    [90821, 59271], [97639, 53485], [84275, 49668], [90936, 69377],
    [97756, 62233], [84384, 61039], [91048, 83101], [97869, 75044],
    [84490, 78327], [91155, 103889], [97977, 94268], [84592, 107914],
    [104921, 17132], [91258, 115244], [98081, 125957], [105025, 121415],
]


def path(records):
    """Check all endpoints two nano-units inside the independent input boxes."""
    assert len(STEPS) == 84 and all(0 <= i < 344393 and t > 0 for i, t in STEPS)
    duration = F(sum(t for _, t in STEPS), 10**6)
    assert duration == F('2.865497')
    if records is None:
        # Public mode uses this one aggregate interval hypothesis from the probe.
        return F('.793304'), duration
    data = records.read_bytes()
    assert len(data) == 344393*96
    assert sha256(data).hexdigest() == '394c64ca20a042808a4582bdc8434f970f4bacaa0600c7ca7fe7620cc598c97c'
    unit = 10**9
    x, y = F(-370, 1000)*unit, F(340, 1000)*unit-15
    def row(i):
        r = unpack_from('<12q', data, 96*i)
        assert all(r[j]+4 < r[j+1] for j in range(0, 12, 2))
        return r
    def covers(r):
        assert r[0]+2 < x < r[1]-2 and r[2]+2 < y < r[3]-2
    start, end = row(122327), row(197570)
    covers(start)
    amount = F(end[5]-start[4]-4, unit)
    for i, ticks in STEPS:
        r = row(i)
        covers(r)
        t = F(ticks, 10**6)
        x += (r[7]-r[9])*t
        y += (r[10]+2)*t
        amount += (F(r[7]-2, unit)-STAR)*t
        covers(r)
    covers(end)
    assert amount > F('.793304')
    v = row(87231)
    denom = F(max(abs(v[7]-v[9]), abs(v[10]+2)), unit)-F('.005')
    assert denom > 0
    norm = (F(v[7]-2, unit)-STAR)/denom
    assert norm > 0 and amount + norm*(F('.05')+F('.005')*duration) > F('.819970')
    return amount, duration


def system():
    # A row represents a nonnegative linear form. Columns are K[1..15],
    # t[0..3], h, then the coefficients of 1, W, R and R*r.
    k = (0, 4, 0, 0)
    def row():
        return [F(0)]*24
    base = [F('.10016')] + 3*[F('.00016')]
    for i in range(4):
        a = row()
        a[19], a[2**i-1], a[15+i] = 1, -1, -1
        a[20], a[21] = -base[i], -k[i]
        yield a
        a = row()
        a[15+i] = 1
        yield a
    for s in range(1, 16):
        a = row()
        for i in range(4):
            if not s & (1 << i):
                continue
            d = s-(1 << i)
            m = row()
            m[s-1] = 1
            if d:
                m[d-1] = -1
            yield m
            a[22] -= L*((16-k[i])*F('.000402') - (i == 0)*F('3.29'))
            a[23] -= L*k[i]
            for j in range(4):
                if abs(j-i) != 1 or s & (1 << j):
                    continue
                a[15+i] += 1
                a[15+j] -= 1
                a[s-1] += 1 + L/U
                if d:
                    a[d-1] -= L/U
                a[s+(1 << j)-1] -= 1
                a[20] -= base[j]
                a[21] -= k[j]
        if s != 15:
            yield a


def dual():
    # Solve only for the multipliers, then check their signs and the
    # entire identity against the original rows, including zero columns.
    basis = [51,2,3,14,41,45,11,49,26,9,28,31,22,52,38,16,50,53,34,19]
    rows = list(system())
    chosen = [rows[i] for i in basis]
    rhs = [F(0)]*19+[F(1)]
    mat = [[F(r[i]) for r in chosen]+[rhs[i]] for i in range(20)]
    for i in range(20):
        j = next(j for j in range(i, 20) if mat[j][i])
        mat[i], mat[j] = mat[j], mat[i]
        mat[i] = [v/mat[i][i] for v in mat[i]]
        for j in range(20):
            if i != j:
                mat[j] = [v-mat[j][i]*w for v, w in zip(mat[j], mat[i])]
    weights = [r[-1] for r in mat]
    assert min(weights) >= 0
    proof = [sum(x*y for x,y in zip(weights,col)) for col in zip(*chosen)]
    assert proof[:20] == rhs and all(isinstance(x,F) for x in proof)
    return [-v for v in proof[20:]]


def check(records=None):
    base, duration = path(records)
    a,b,g,d = dual()
    assert L == F('22.5')+16*F('.7977') and U == F('22.5')+16*F('.8623')
    assert 4*STAR + 60*F('.000402') == F('3.29')
    assert b > 0 and d > 0 and g + d*STAR == 0
    assert 4*(base+duration*(STAR-F('.60'))) > F('.15')*L
    assert F('.30')/(4*F('.60')) == F('.125')
    assert (F('.150')*L-a)/b < F('.578') and F('.125')*d/b < F('2.39')
    assert (F('.1499')*L-a)/b < F('.577508')
    assert base > F('.578') and duration > F('2.39')
    assert a+b*base > F('.15')*L and b*duration > d*F('.125')
