import FormalProof4FHE.LWE.GSWOneCircularOverlap

/-! # One rank-one mask change for the whole triangular table -/

open Matrix OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Overlap
open GSWSelfKey Prediction Recycle

variable {q d : ℕ} [NeZero q] (a : ℕ)
  (K : BatchTranscript (ZMod q) d (d.choose 2) → ProbComp Bool)
local notation "N" => d.choose 2
local notation "Raw" => BatchTranscript (ZMod q) d (d.choose 2)
local notation "Masks" => Table (Vec q d) (d.choose 2)

def probe (u : Bits d) (j : Fin (d+1)) (X : Raw) : ProbComp Bool := do
  let R ← $ᵗ Vec q N
  K (X.1 - rows (delta u R), X.2 - (j.val : ZMod q) • R)

def smear (c : ZMod q) (X : Raw) : ProbComp Bool := do
  let R ← $ᵗ Vec q N
  K (X.1, X.2 + c • R)

variable (s u : Bits d) (f : Vec q (d.choose 2))
def draw := Query.fixed s a f <$> ($ᵗ Masks)

theorem law (j : Fin (d+1)) :
    evalDist (draw a s f >>= probe K u j) =
      evalDist (draw a s f >>= smear K ((count s u).val - (j.val : ZMod q))) := by
  simp only [draw, probe, smear, map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
  rw [evalDist_bind_bind_swap, evalDist_bind_bind_swap ($ᵗ Masks)]
  refine evalDist_bind_congr' _ fun R ↦ ?_
  let E := Equiv.addRight (delta u R)
  conv_lhs => rw [← evalDist_bind_bijective_uniform_cross E E.bijective]
  refine evalDist_bind_congr' _ fun A ↦ ?_
  have he : rows (E A) = rows A + rows (delta u R) := rfl
  simp only [Query.fixed, encode, batch, he, add_sub_cancel_right, vecMul_add, phase, sub_smul]
  congr 2
  abel

theorem correct :
    evalDist (draw a s f >>= probe K u (count s u)) = evalDist (draw a s f >>= K) := by
  rw [law, sub_self]
  refine evalDist_bind_congr' _ fun X ↦ ?_
  simp only [smear, zero_smul, add_zero, Prod.mk.eta]
  exact SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero _ (by simp) _

omit [NeZero q] in
theorem full (z : Vec q N) : High.shift a (N+1) z = shift a z := by
  funext i
  simp [High.shift, shift, Nat.lt_succ_of_lt i.isLt]

theorem absorb (c : ZMod q) (hc : c ∣ (2 : ZMod q)^a) (X : Raw) :
    evalDist (smear (High.reduction a K) c X) = evalDist (smear K c X) := by
  obtain ⟨w,hw⟩ := hc
  unfold smear High.reduction High.applyShift
  rw [evalDist_bind_bind_swap]
  conv_rhs => rw [← SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero
    ($ᵗ Vec q N) (by simp)]
  refine evalDist_bind_congr' _ fun z ↦ ?_
  let E := Equiv.addRight (w • z)
  conv_rhs => rw [← evalDist_bind_bijective_uniform_cross E E.bijective]
  refine evalDist_bind_congr' _ fun R ↦ ?_
  simp only [E, Equiv.coe_addRight, smul_add, smul_smul, full, shift, hw, add_assoc]

theorem cancel {r : ℕ} (hq : q = 2^r) (hd : d < 2^a) (j : Fin (d+1)) (hj : count s u ≠ j) :
    evalDist (draw a s f >>= probe (High.reduction a K) u j) =
      evalDist (draw a s f >>= probe K u j) := by
  rw [law, law]
  exact evalDist_bind_congr' _ (absorb a K _ (wrong a hq hd _ _ hj))

end FormalProof4FHE.LWE.GSWOneCircular.Overlap
