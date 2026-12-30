/- Appended after Five.lean, before the generated exact records. -/
namespace Five
-- A fixed power-of-two unit for each file, chosen without rounding.
structure CellStep where
  before : Int
  after : Int
  rate : Int
  excluded : Int

def chain (initial now : Int) : List CellStep → Bool
  | [] => true
  | x :: xs =>
    (now == x.before) && decide (x.after ≤ now) &&
    decide (x.excluded < x.after) &&
    (x.after == initial || decide (x.rate + 2*(x.before - x.after) < 0)) &&
    (if xs.isEmpty then x.after == x.before else true) &&
    chain initial x.after xs

def cellOK (old first : Int) (xs : List CellStep) : Bool :=
  decide (20*first ≥ 20*old + 2^128) && xs.length == 33 &&
  chain first first xs

-- Lower and upper tile bounds packed in dyadic units, with comparison
-- targets in millionths. Scale the five-cell residual before rounding.
def bandOK (a l e lo hi el eh : Int) : Bool :=
  decide (a*2^128 ≤ 1000000*lo ∧ 1000000*hi ≤ 728000*2^128 ∧
          l*2^128 ≤ 1000000*el ∧ 1000000*eh ≤ e*2^128)

end Five
