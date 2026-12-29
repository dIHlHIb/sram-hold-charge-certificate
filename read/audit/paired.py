"""Optional diagnostics using explicit devices. No inference about yield."""
import math
import random
from statistics import median
from spice import model, simulate, at, crossing, cases


def inspect(tr, base=0, sign=1):
    for begin, bound in [(29, 50.322), (35, 69.205)]:
        readings = [sign*at(tr, base+t) for t in (begin, 40)]
        readings.extend(sign*p[1] for p in tr if base+begin <= p[0] <= base+40)
        if min(readings) < bound:
            raise ValueError('sample below comparison bound')
    if any(p[4] <= .68 or p[5] >= .32 or p[6] >= 1.32 or p[7] <= -.32 for p in tr):
        raise ValueError('storage excursion')
    if not math.isfinite(crossing(tr)):
        raise ValueError('missing crossing')


def experiment(path):
    models = model(path)
    rng = random.Random(781931)
    values = []
    for _ in range(32):
        rows = [([rng.uniform(-30, 30) for _ in range(6)],
                 bool(i and rng.getrandbits(1)), '0') for i in range(64)]
        pair = [simulate(models, rows, cap=100, step=100, delay=d, off=44, stop=44)
                for d in (0, 9)]
        for tr in pair:
            inspect(tr)
        values.append([at(tr, t) for t in (20, 35) for tr in pair])
    for label, col in zip(('linear20', 'delayed20', 'linear35', 'delayed35'), zip(*values)):
        print(f'{label} min {min(col):.3f} median {median(col):.3f} mV under 50 {sum(x<50 for x in col)}/32')
    rows = [(cases['weak'], False, '5u')]+[(cases['fast'], True, '-5u')]*63
    times = []
    for step in (100, 50):
        tr = simulate(models, rows, cap=110, plateau=.98, delay=9, step=step, off=44,
                      stop=128, again=84, skew=.003, drain=10)
        inspect(tr)
        inspect(tr, 84, -1)
        if max(abs(1-at(tr,84,i)) for i in (2,3)) > .003:
            raise ValueError('release error')
        times.append(crossing(tr))
    print(f'Two-read step comparison, first crossing change {abs(times[1]-times[0]):.10f} ps')
