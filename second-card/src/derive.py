"""Turn the published 45 nm, 1 V sources into the 32 nm, 0.9 V ones.
Every edit is listed here with the number of places it must hit. Nothing else changes."""
from pathlib import Path

DIGEST = ('e1a3fde4d8cf5cb7', '922fc6b1320ef8d4')
CARD = '3b93783a09c69625bc0badb863343958cb4b3311472e18c6be0f800b7c2149f1'

EDITS = {
    'card.cpp': [(*DIGEST, 1)],
    'device.h': [('dec(45e-9)', 'dec(32e-9)', 1)],          # drawn length
    'column.hpp': [
        ('Law(1000,C::offset)', 'Law(900,C::offset)', 1),   # supply
        ('accessBox({1,0,1-i})', 'accessBox({mv(900),0,i?B(0):mv(900)})', 1),  # charge origin of the access source
        ('accessRange(s,700,1100,l,h)', 'accessRange(s,600,1000,l,h)', 1),     # guard
        ('997,1003,-30,30', '897,903,-30,30', 1),           # launch
        ('1000,1000,-30,30', '900,900,-30,30', 1),          # initial clamp
        # Finer access boxes near full drive.
        ('for(int g=gmin;g<gmax;g+=10)for(int d=dmin;d<=dmax;d+=40){',
         'const int gs=gmin>=690?5:10,ds=gmin>=690?10:40;\n'
         '    for(int g=gmin;g<gmax;g+=gs)for(int d=dmin;d<=dmax;d+=ds){', 1),
        ('min(d+40,dmax)', 'min(d+ds,dmax)', 1),
        ('min(g+10,gmax)', 'min(g+gs,gmax)', 1),
        ('if(d+40>=dmax)break;', 'if(d+ds>=dmax)break;', 1),
        # Finer word-line bins, plateau from 850 mV (880 mV less 30 mV offset) to 930 mV.
        ('for(int g=30;g<950;g+=40)v.push_back(get(g,g+40));',
         'for(int g=30;g<850;){int h=g<690?min(690,g+40):g+10;v.push_back(get(g,h));g=h;}', 1),
        ('for(int g=950;g<1030;g+=20)v.push_back(get(g,g+20));',
         'for(int g=850;g<930;g+=5)v.push_back(get(g,g+5));', 1),
        ('(on?1030:30)', '(on?930:30)', 1),
        ('.first==950', '.first==850', 1),
    ],
    'ports.cpp': [
        ('for(int d=700;d<1100;d+=20)', 'for(int d=600;d<1000;d+=20)', 1),
        ('mv(1030)', 'mv(930)', 1),
        ('997,1003,-30,30', '897,903,-30,30', 1),
        ('accessRange(s,700,850,g,h)', 'accessRange(s,600,750,g,h)', 1),
        ('accessRange(s,990,990,-30,1030)', 'accessRange(s,890,890,-30,930)', 1),
        ('accessRange(s,930,1100,950,1030)', 'accessRange(s,830,1000,850,930)', 1),
    ],
}


def derive(source, out, names):
    for name in names:
        text = (Path(source)/name).read_text()
        for old, new, count in EDITS.get(name, []):
            if text.count(old) != count:
                raise ValueError(f'{name}: expected {count} of {old!r}')
            text = text.replace(old, new)
        (Path(out)/name).write_text(text)


def assumptions(card):
    """The law reads one name where the card has several. Those must agree."""
    import re
    parts = re.split(r'(?im)^\.model\s+', Path(card).read_text())[1:]
    if len(parts) != 2:
        raise ValueError('two models expected')
    pairs = ('toxm toxe', 'toxref toxe', 'cgso cgdo', 'cgsl cgdl', 'ckappas ckappad',
             'jss jsd', 'jsws jswd', 'jswgs jswgd', 'mjsws mjswd', 'mjswgd mjswd', 'mjswgs mjswd')
    for part in parts:
        t = {a.lower(): float(b) for a, b in re.findall(r'(\w+)\s*=\s*([^\s=]+)', part)}
        for pair in pairs:
            a, b = pair.split()
            if t[a] != t[b]:
                raise ValueError(f'the law assumes {a} = {b}')
