/-! Integer upper rounding for the first picosecond. Rho endpoints are
    in thousandths, charge in units of 1/24000000, current in millionths. -/
namespace Delay.Grid
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

def edges : List (Nat × Nat) :=
  [(0,250),(250,650),(650,1000),(1000,1200),(1200,1300),(1300,1350),(1350,1400),
   (1400,1410),(1410,1425),(1425,1450),(1450,1500),(1500,1560),(1560,1652)]

def width (m : Nat) := 512160+63000*m
def remote (m : Nat) := 1808160-452000*m
def gain (m : Nat) := 509*(1335178*m+77000)
def fh (m : Nat) := 1062028-201355*m
def loss (m : Nat) := 201355*max 1 m-62028
def up (a b : Nat) := a/b+1
def bank (m h : Nat) := remote m + up (1035*(max 743400000000 (h*gain m) +
    1000000*(width m+100000))) 1000000000
def coeff (m l : Nat) := up (1625*((2250000+fh m)*l*1000 +
    max 743400000000 (l*gain m) + (width m+remote m)*1000000))
    (max 1400 l*l*1000)
def pulse (m l d i : Nat) :=
  min 3250000 (min (up (65*(2400000*(d+1)+(3250000-loss m)*(24-i))) 2688)
    (if l = 0 then 3250000 else up (coeff m l*(24-i)) 24))
def delta (W X a r : Nat) :=
  up (621000*W+24*r*a-(1200000*X+24*r*1000000)) (max 1200000 (24*r+600000))
def addX (W X a l h : Nat) :=
  let f := delta W X a
  max (f (621*l)) (max (f (621*h)) (f (min (621*h) (max (621*l) 25000))))
def run (m l h d : Nat) : Nat → Nat × Nat
  | 0 => (24*(bank m h+8000000-100000*d),0)
  | i+1 =>
    let p := run m l h d i
    let j := pulse m l d i
    let S := p.1+j-loss m
    let W := max p.1 S - 192000000
    (S,p.2+addX W p.2 (fh m+j) l h)
def check (m l h d : Nat) :=
  decide ((run m l h d 24).2+24*width m < 24*1965*max 1400 l)
def row (m l h : Nat) := (List.range 56).all (check m l h)
def batch (m : Nat) := edges.all fun p => row m p.1 p.2

end Delay.Grid
