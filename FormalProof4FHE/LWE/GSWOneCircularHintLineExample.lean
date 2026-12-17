import FormalProof4FHE.LWE.GSWOneCircularHintLineRank

/-! # A shared-factor certificate beyond the mixed cost bound -/

namespace FormalProof4FHE.LWE.GSWOneCircular.Hint.Line.Rank.Example
open Mixed Fraction

def X : BatchTranscript (ZMod 4096) 2 1 := (Matrix.of fun _ _ ↦ 1, 0)

def base : Witness 2 1 where
  B := 0
  quad := {
    digits := fun _ ↦ ⟨0, 0⟩
    diag := fun _ ↦ 262144
    skew := fun i j ↦ if i = 1 ∧ j = 0 then 262144 else 0
    shift := 0 }

theorem passes :
    Rank.Valid X base 0 1 128 (fun _ ↦ 64) (fun _ ↦ 1) 1 (8/2) := by
  unfold Rank.Valid
  simp only [Fin.sum_univ_two]
  decide +kernel

theorem no_mixed (C : Witness 2 1) : ¬ Mixed.Valid X C 0 1 128 1 8 := by
  let _ : Unique (Index 1) := ⟨⟨(0, 0)⟩, fun x ↦ Subsingleton.elim x _⟩
  intro h
  unfold Mixed.Valid at h
  simp only [Fin.sum_univ_two, Fintype.sum_unique] at h
  rw [show (default : Index 1) = (0,0) by rfl] at h
  have hs : (residual X C 0 1 128 0 1).natAbs + (residual X C 0 1 128 1 0).natAbs ≤ 32768 := by
    omega
  have hc : charge 2 1 (C.quad.digits (0,0)) + cost C 1 ≤ 8 := by omega
  norm_num [charge, cost, Fin.sum_univ_one, Fin.sum_univ_two] at hc
  have ha (i : Fin 2) : Carry.lift (X.1 i 0) = 1 := by rfl
  have hh (i j : Fin 2) : tensor X C.quad.digits i j =
      coeff 4096 (C.quad.digits (0,0)) := by
    unfold tensor
    rw [Fintype.sum_unique]
    change _ * (Carry.lift (X.1 i 0) * Carry.lift (X.1 j 0)) = _
    rw [ha, ha, mul_one, mul_one]
    rfl
  norm_num [Mixed.residual, delta, hh, ha, coeff, Fin.sum_univ_one] at hs
  clear h
  by_cases ht : 0 ≤ C.quad.shift 1 0 + C.quad.shift 0 1 <;> omega

end FormalProof4FHE.LWE.GSWOneCircular.Hint.Line.Rank.Example
