"""Optional local device regeneration. Outputs never go in the release tree."""
import hashlib
import json
import os
from pathlib import Path
import sys


def regenerate(base, card, work):
    here = Path(__file__).resolve().parents[1]
    assert not work.is_relative_to(here) and not card.is_relative_to(here)
    assert not work.is_relative_to(base / 'capacity')
    src, ref = base/'capacity/src', base/'capacity/evidence'
    sys.path.insert(0, str(src))
    from replay import check_arithmetic, compiler, execute, FLAGS
    manifest = json.loads((src.parent/'manifest.json').read_text())
    assert hashlib.sha256(card.read_bytes()).hexdigest() in (manifest['card_sha256'], 'c9ed2e513523c57a76912a35b2860cb85e4aaa3402b69757d84efa9cc2fb8410')
    assert sys.byteorder == 'little' and manifest['compile'] == FLAGS
    work.mkdir(mode=0o700)
    os.environ.update(TMPDIR=str(work), CLANG_MODULE_CACHE_PATH=str(work/'modules'))
    cxx = compiler()
    execute(cxx, *FLAGS, src/'card.cpp', '-o', work/'reader')
    header = work/'params.inc'
    assert execute(work/'reader', card, header) == (
        f"card values accepted (digest {manifest['value_digest']})\n")
    check_arithmetic(card, header.read_text())
    execute(cxx, *FLAGS, '-I', work, '-I', src, here/'src/probe.cpp', '-o', work/'probe')
    report = execute(work/'probe', ref/'levels.csv', work/'ports.csv', work/'records.bin')
    assert report == ((ref/'coverage.txt').read_text().split('Identical port')[0] +
                      'residual checks complete\n')
    assert (work/'ports.csv').read_bytes() == (ref/'ports.csv').read_bytes()
    return work/'records.bin'


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('assertions required')
    regenerate(*(Path(a).resolve() for a in sys.argv[1:]))
