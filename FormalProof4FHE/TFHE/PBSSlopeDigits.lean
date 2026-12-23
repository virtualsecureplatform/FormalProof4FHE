module
public import FormalProof4FHE.TFHE.PBSFoldedExamples
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Slope
open Double Triple.Dormant Fiber Smooth Rectangle
/-- Maximum multiplicity at one base-four place. At the top
place the difference wraps around modulo four. -/
def choices (top : Bool) (z : ℤ) : ℕ :=
  if top then if z%4 = 0 then 4 else 2
  else if z = 0 then 4 else if |z| = 1 then 2 else 1

abbrev Pair := Fin 4 × Fin 4
def permits (top : Bool) (p q : Pair) :=
  legal top (p.1,p.2,q.1,q.2)

abbrev Allowed (top : Bool) (q : Pair) := {p : Pair // permits top p q = true}

theorem local_bound (top : Bool) (q : Pair) :
    Fintype.card (Allowed top q) ≤ choices top (Rectangle.val q.1 - Rectangle.val q.2) := by
  unfold Allowed
  rw [Fintype.card_subtype]
  exact (show ∀ (t : Bool) (u : Pair),
    (Finset.univ.filter (fun p => permits t p u = true)).card ≤
      choices t (Rectangle.val u.1 - Rectangle.val u.2) by decide +kernel) top q

/-- For n+1 places, an envelope uniform in the demanded pair
of parity responses, keeping the rounded difference z fixed. -/
def height : ℕ → ℤ → ℕ
  | 0,z => choices true z
  | n+1,z =>
    let a := height n (z/4)
    let b := height n (z/4+1)
    if z%4 = 0 then 4*a else if z%4 = 1 then 2*a
    else if z%4 = 2 then max a b else 2*b

theorem adjacent (n : ℕ) (z : ℤ) :
    height n z ≤ 2 * height n (z+1) ∧ height n (z+1) ≤ 2 * height n z := by
  induction n generalizing z with
  | zero => simp only [height,choices,ite_true];split_ifs <;> omega
  | succ n ih =>
    have h := ih (z/4)
    by_cases hz : z%4 = 3
    · rw [height,height,show (z+1)/4 = z/4+1 by omega]
      simp only [hz,show (z+1)%4 = 0 by omega]
      norm_num
      omega
    rw [height,height,show (z+1)/4 = z/4 by omega]
    split_ifs <;> omega
end Circuit.Slope
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
