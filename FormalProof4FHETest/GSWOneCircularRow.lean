import FormalProof4FHE.LWE.GSWOneCircularHintGramRow

/-! Regression for an auxiliary matrix where a unit row scale enables a nonzero residual. -/

namespace GSWOneCircularRowTest
open FormalProof4FHE.LWE.GSWOneCircular.Hint.Gram.Moment.Divisor

def masks : Masks 8 2 2 := Matrix.of fun i j ↦
  if i = j then (if i = 1 then 3 else 1) else 0

def proposal (A : Masks 8 2 2) : Coeff 2 :=
  if A 1 1 = 1 then (fun t ↦ if t.1 = 0 ∧ t.2 ≠ 0 then 1 else 0) else 0

def found := Row.select 0 1 4 1 6 (by decide) proposal masks

#guard !decide (hit masks (proposal masks) 0 1 4 1 6)
#guard !decide (hit masks (Shear.search 0 1 proposal 4 1 6 masks) 0 1 4 1 6)
#guard decide (hit masks found 0 1 4 1 6)
#guard mismatch masks found 0 1 4 0 1 == -1

end GSWOneCircularRowTest
