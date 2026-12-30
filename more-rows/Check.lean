/- Lean 4.19.0. Numerical lemmas, by kernel evaluation only.
   Integer units: 10^-9 fC, 10^-9 mA and microvolts. -/
namespace Safe
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

def U (mv : Int) : Int := mv * 70000  -- 70 fF times microvolts
def gamma (x : Int) := (1035*x)/1000
def wire (x : Int) := (1652*max x 0 + 999)/1000
def J : Int := 14480000
def rev : Int := 507000

structure Config where
  n : Nat
  head : Int
  far : Int
  f : Int
  on : Int
  off : Int
  up : Int
  keep : Int
  ceiling : Int
  e : Int
  a : Int
  t1 : Int
  t2 : Int
  dropLimit : Int
  riseLimit : Int
  highDrop : Int
  lowVoltage : Int

def five : Config := ⟨5,4470000000,0,114000,890000,10100,10100,47000000,55000000,
                        250000000,0,40,25,293500,67000,27900,929000⟩
def shared : Config := ⟨5,2800000000,2800000000,161000,846000,10100,10100,47000000,56000000,
                        750000000,750000000,58,38,293100,83100,28200,927600⟩
def smallWidth (c : Config) : Int :=
  if c.n==5 && c.far>0 then 30000000 else 5000000
def nine : Config := ⟨9,7600000000,7600000000,153000,863000,5000,5000,85000000,94000000,
                        65000000,65000000,62,39,286300,97300,28300,925300⟩
def twelve : Config := ⟨12,12300000000,12300000000,160000,847000,250,5000,81000000,86000000,
                        65000000,65000000,69,45,293200,97000,29820,927500⟩

def b (c : Config) := 100160000+c.e
def z (c : Config) := 160000+c.a

-- Static comparison using independently synthesized witnesses at R=0 and 20 ohms.
-- All shifts are in charge units. Interpolate K and both references.
def corner (B C p q f h ceiling r : Int) : Bool :=
  let A := C+r*p/10
  let L := B+r*q/10
  let w := if A+L>0 then (L-A)/2 else max 0 L-max 0 A
  let K := 100000 + gamma (max 0 (max (A+w) (L-w)))
  let X := max (U f) (U h-w)
  let Y := X+w
  decide (0≤B ∧ 0≤C ∧ p+q<0 ∧ 0<K ∧ U f≤X ∧ U h≤Y ∧
          10000*K>1035*(10*(C+Y-X)+r*p) ∧
          10000*K>1035*(10*(B+X-Y)+r*q) ∧
          X+B+K<U ceiling ∧ Y+C+K<U ceiling)
def pair (B C p q f h ceiling : Int) :=
  corner B C p q f h ceiling 0 && corner B C p q f h ceiling 14

def originalDrop (c : Config) (k m : Int) : Bool :=
  -- weight w is ten times the total number of joint-load equivalents
  let w := if c.n==5 && k>=2 then 10*k-12 else 0
  let v := if c.n==5 then (if k==0 then 44 else 10*m) else 0
  let H := if c.n==5 && k==1 then 1336000000 else 1241000000
  let f := if w>0 then 150100 else c.f
  let t := if c.n==5 then 150100 else c.f
  decide (0≤w ∧ w≤10*k ∧ 0≤v ∧ v≤10*m ∧ f≥c.f ∧
     (w=0 ∨ f>150000) ∧ (v=0 ∨ t>150000) ∧
     (k=0 ∨ f>150000 ∨ H=1336000000) ∧
     (m=0 ∨ t>150000) ∧ (c.f≤t ∨ c.far=0)) &&
  pair (b c+452000000*k+91300000*w) (z c+452000000*m+91300000*v)
    (J+10000000+k*H-w*46853300-c.head)
    (J+m*1241000000-v*46853300-c.far) f t c.dropLimit

def drop (c : Config) (k m : Int) : Bool :=
  if c.n==5 && c.far>0 then
    let width := 452000000+9130000*38
    let rate := 1241000000-4685330*38
    decide (c.f>150000) &&
      pair (b c+width*k) (z c+width*m)
        (J+10000000+rate*k-c.head) (J+rate*m-c.far) c.f c.f c.dropLimit
  else originalDrop c k m

def rise (c : Config) (k m : Int) : Bool :=
  let B := b c+452000000*k
  let C := z c+452000000*m
  if c.n != 12 then
    pair B C (10000000+k*rev-41000000) (m*rev+1000000) c.up c.up c.riseLimit
  else
    let l := c.ceiling+10000000+(k+m)*rev
    let P := 1000000+10*(l+100000)
    let K := P+4*(l+100000)
    let X := 1000000+1035*(K+C+wire l)/2035
    let Y := 1000000+1035*(K+B+wire l)/2035
    decide (c.up=5000 ∧ 82600*95000<U (1000000+c.up-c.on) ∧
      0<X ∧ 0<Y ∧ 0<l ∧ (k+m)*rev+11000000<41000000 ∧
      1000*X>1035*(max 0 (K-X+C)+wire l) ∧
      1000*Y>1035*(max 0 (K-Y+B)+wire l) ∧ Y<P+277000000*k ∧
      U c.up+X+B<U c.riseLimit ∧ U c.up+Y+C<U c.riseLimit)

-- Actual fC for the dynamic comparisons. S and X increase by the same
-- amount going backwards. At the remote singleton the opposite term is <= 0.
def window (B C p q v entry dt S X : Int) : Bool :=
  decide (0≤dt ∧ 0≤v ∧ 0<X ∧ X≤S ∧ entry≤X+v*dt ∧
          p+q+v<0 ∧ 1000*S>1035*(B+wire (q+v)) ∧
          1000*X>1035*(S-X+C+wire (p+v)))

def high (c : Config) (k m : Int) : Bool :=
  let B := 100160000+smallWidth c+103000000*k
  let C := 160000+103000000*m
  let p := J+10000000-c.keep
  let v := c.keep-39000000
  let L := B+277000000*k
  let R := C+277000000*m
  let S0 := 1000000+gamma (max (L+wire J) (R+wire p))
  let A := C+wire (p+v)
  let S := max (S0-70*v) (1000000+gamma (max A (B+wire (J+v))))
  let X := max (S0-70*v) (100000+1035*(S+A)/2035)
  if c.n == 5 then
    let K : Int := 240000000
    let E : Int := 1180000000
    let H := max (E-70*v) (1000000+gamma (max A (B+wire (J+v))))
    let W := max (E-70*v) (100000+1035*(H+A)/2035)
    decide (c.off≥5000 ∧ K>140000*(5000-c.off)+10*(2*J+65000000) ∧ E>K ∧
      1000*E>1035*(max 0 (K-E+L)+wire J) ∧
      1000*E>1035*(max 0 (K-E+R)+wire (J+65000000))) &&
    window B C p J v E 70 H W && decide (U c.off+B+W<U c.highDrop)
  else if c.n != 12 then
    window L R p J 0 0 10 S0 S0 && window B C p J v S0 70 S X &&
      decide (c.off≥5000 ∧ U c.off+B+X<U c.highDrop)
  else
    let K : Int := 1680000000
    let E : Int := 3250000000
    let v1 : Int := 41000000
    let v2 : Int := 10000000
    let H := max (E-64*v1) (1000000 + gamma (max (B+wire (J+v1)) (C+wire (p+v1))))
    let W := max (E-64*v1) (100000+1035*(H+C+wire (p+v1))/2035)
    let F := max (H-6*v2) (1000000 + gamma (max (B+wire (J+v2)) (C+wire (p+v2))))
    let Z := max (W-6*v2) (100000+1035*(F+C+wire (p+v2))/2035)
    decide (c.off≤5000 ∧ 82600*(5000-c.off)<E ∧ K>165200*(5000-c.off)+10*(2*J+60000000) ∧ E>K ∧
      1000*E>1035*(max 0 (K-E+L)+wire J) ∧
      1000*E>1035*(max 0 (K-E+R)+wire (J+60000000))) &&
    window B C p J v1 E 64 H W &&
    window B C p J v2 W 6 F Z &&
    decide (H≤F+6*v2 ∧ U c.off+B+Z<U c.highDrop)

-- Both individual rates <= l. The sum rate is <= l minus credit.
def stage (B l credit v dt entry S : Int) : Bool :=
  decide (0≤dt ∧ 0≤v ∧ 0<S ∧ l+v<credit ∧ entry≤S+v*dt ∧
          1000*S>1035*(B+wire (l+v)))
def low (c : Config) (many : Bool) : Bool :=
  let n := Int.ofNat c.n
  let l := c.ceiling+10000000+rev*n
  let W := b c+z c+452000000*n
  let B := b c+z c+(if many then 166000000*n else 103000000*n+63000000)
  let t := if many then c.t2 else c.t1
  let A := if many then 201350000 else 0
  let v := 528750000+A-l-100000
  let w := min 120000000 (201350000+A-l-100000)
  let K := 165200*(1005000-c.on)+1000000
  let P := K+10*(l+100000)+W  -- reserve for the plateau change of origin
  let S := max (P-v*t) (1000000+gamma (B+842000000+wire (l+v)))
  let T := max (S+842000000-w*(70-t)) (1000000+gamma (B+wire (l+w)))
  decide (0<l ∧ 0<K ∧ 1000*K>1035*(W+wire l) ∧ c.on<1005000) &&
  stage (B+842000000) l (528750000+A) v t P S &&
  stage B l (201350000+A) w (70-t) (S+842000000) T &&
  decide (U c.on+B+T<U c.lowVoltage)
def tests (c : Config) : Bool :=
  decide (c.dropLimit≤297600 ∧ c.riseLimit≤97600 ∧
          c.highDrop≤30000 ∧ c.lowVoltage≤930000 ∧
          c.up≥5000 ∧ c.f>5000 ∧ c.off>0 ∧ 1000000-c.f<c.on ∧
          c.keep<c.ceiling ∧ c.e≥5000000) &&
  (List.range (c.n+1)).all (fun i =>
    let k := Int.ofNat i
    let m := Int.ofNat (c.n-i)
    drop c k m && rise c k m && high c k m) &&
  low c false && low c true

def inputs : Bool :=
  decide ((72*55000001*37665: Int)<160000*1000000000 ∧
    2*(24*55000001*37665+12*235000001*226152)<1400000*1000000000 ∧
    36*402000<J ∧ 24*402000+12*2212100<36200000 ∧
    79314000+660400000+590570000+50000*680<1365000000 ∧
    660347221<660400000 ∧ 769066387+5000*680<772467000 ∧
    531360803-5000*522>528750000 ∧
    522*(370557001+1191350479+50000000)<842000000000 ∧
    79314000+206625000≥277000000 ∧ 79314000+206625000<452000000 ∧
    80000000+197000000=277000000 ∧ 277000000<452000000 ∧
    79314000+372494000<452000000 ∧ 372494000-206625000<166000000 ∧
    300000000-197000000=103000000 ∧ 80000000+300000000=380000000 ∧
    1241000000-772467000=468533000 ∧ 1365000000-452000000=913000000)

-- Return. B0=.1014, B1=.0014. w <= .05/70 + .02*.0366.
-- exp(.8) > 2.225 by the terms through degree 5.
def back : Bool :=
  let d : Int := 1035*(101400000+1400000)/2000
  let E := d+101400000
  let F := d+1400000+50000000+51240000
  decide (40*2080>36200+10000+36600 ∧ 36200<36300 ∧ 36300<36600 ∧
          826*16<22000 ∧ 826*16*136<1800000 ∧
          E<U 2400 ∧ F<U 2400 ∧
          10000+8000+3200+853+170+27≥22250 ∧
          298000*(1000:Int)^8<500*2225^8 ∧
          U (2090+500)+E<U 5000 ∧ U 2090+70*1360*500+F<U 5000 ∧
          297600+2400=300000 ∧ 97600+2400=100000)

-- After 16 ps the recovering cells have become idle. Use exp(.64)>1.895.
def ready : Bool :=
  let d : Int := 1035*(100160000+160000)/2000
  let E := d+100160000
  let F := d+160000+50000000+21000000
  decide (100000+64000+20480+4369+699>189500 ∧
    298000*136*(1000:Int)^4<(36500-2090-2400)*100*1895^4 ∧
    40*1100>10000+14480+15000 ∧ 14480<14900 ∧ 14900<15000 ∧
    36500*(1000:Int)^6<800*1895^6 ∧
    U (1110+800)+E<U 4100 ∧ U 1110+70*1360*800+F<U 4100)
theorem renewed : ready = true := by decide +kernel
#print axioms renewed

-- Knee coordinates and keeper offset in microvolts. Boost limits in
-- nano-mA, g10 in tenths of mS, lag in 10^-4 ps.
def hardware (c : Config) (x y l u G B H g10 k d lag : Int) : Bool :=
  let other := if c.far>0 then 1000000 else 0
  let gap := if c.n==12 then 10 else 100
  let drive := min (1000*G*(c.f-100)) B
  decide (1000000-c.f+100≤x ∧ x<y ∧ y<l ∧ l<u ∧ u≤c.on-100 ∧
    c.f-100>c.off ∧ drive≥c.far ∧ drive+c.keep≥c.head ∧
    c.keep>0 ∧ 0≤B ∧ B≤H ∧ 0≤lag ∧
    100*g10*(c.off-gap-d)≥c.keep ∧ 100*g10*(c.up-100-d)≥43000000 ∧
    43000000-500000≥41000000 ∧ c.keep≤k ∧ k+500000+other≤c.ceiling ∧
    (if c.far>0 then 2 else 1)*(H+500000)+k ≤
      (if c.n==12 then 25686000000 else if c.n==9 then 16094000000
       else if c.far>0 then 5835000000 else 4855000000) ∧
    lag*(H+500000+k+50000000)≤10000*c.e ∧
    lag*(k+50000000)≤10000*smallWidth c ∧
    (c.far=0 ∨ lag*(H+500000)≤10000*c.a))
def actuators :=
  hardware five 886300 887300 888700 889700 40 4430000000 4800000000 49 54000000 300 450 &&
  hardware shared 839500 841500 843500 845500 18 2800000000 2890000000 49 54000000 300 2500 &&
  hardware nine 848000 852000 858000 862000 51 7600000000 8000000000 190 92000000 250 75 &&
  hardware twelve 840500 842500 844500 846500 78 12300000000 12800000000 3800 84000000 20 50
theorem controls : actuators = true := by decide +kernel
-- One near, four far. If the near reference allows global raw current
-- only, the sum alone costs 4.464828. Otherwise even the weakest required
-- joint weight forces the far singleton past the chart limit.
def threshold : Bool :=
  decide ((2*J+10000000+1336000000+4*772467000)=4464828000 ∧
     100*(2*J+10000000+5*1241000000-4464828000)>379*468533000 ∧
     10*913000000>14*468533000 ∧
     1000*(350320000+5*452000000)+1400*(J+4*1241000000)+
       379*(10*913000000-14*468533000)>1000*U 150000)
def nearLimit : Config := { five with head := 4464829000, dropLimit := 297600 }
theorem within_one_nA : threshold = true ∧ tests nearLimit = true := by decide +kernel
#print axioms within_one_nA
theorem next_count :
    (100160000+13*103000000 : Int)*(1000*2035+1035^2)>2100000000*1000*2035 :=
  by decide +kernel
#print axioms next_count
theorem port_rounding : inputs = true := by decide +kernel
theorem restoration : back = true := by decide +kernel
theorem head_check : tests five = true := by decide +kernel
theorem shared_check : tests shared = true := by decide +kernel
#print axioms shared_check
theorem dual_check : tests nine = true := by decide +kernel
theorem edge_check : tests twelve = true := by decide +kernel
#print axioms port_rounding
#print axioms restoration
#print axioms head_check
#print axioms dual_check
#print axioms edge_check
#print axioms controls
end Safe
