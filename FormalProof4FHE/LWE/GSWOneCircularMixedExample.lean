import FormalProof4FHE.LWE.GSWOneCircularMixed

/-! # A single mask requiring both the linear coefficients and a low digit -/

namespace FormalProof4FHE.LWE.GSWOneCircular.Mixed.Example
open Fraction

def X : BatchTranscript (ZMod 4096) 2 1 :=
  (Matrix.of fun i _ ↦ if i = 0 then 1536 else 512, 0)

def witness : Witness 2 1 where
  B := fun i _ ↦ if i = 0 then 1 else 0
  quad := {
    digits := fun _ ↦ ⟨0, -1⟩
    diag := fun i ↦ if i = 0 then 3932160 else -262144
    skew := fun i j ↦ if i = 0 ∧ j = 1 then 786432 else 0
    shift := 0 }

theorem passes : Valid X witness 0 1 128 1 13 := by
  unfold Valid
  simp only [Fin.sum_univ_two]
  decide +kernel

theorem necessary (C : Witness 2 1) (hp : Valid X C 0 1 128 1 13) :
    C.B ≠ 0 ∧ (C.quad.digits (0,0)).low ≠ 0 := by
  let _ : Unique (Index 1) := ⟨⟨(0, 0)⟩, fun x ↦ Subsingleton.elim x _⟩
  unfold Valid at hp
  simp only [Fin.sum_univ_two, Fintype.sum_unique] at hp
  have hsum : (residual X C 0 1 128 0 1).natAbs + (residual X C 0 1 128 1 0).natAbs ≤ 53248 := by
    omega
  have hl : charge 2 1 (C.quad.digits (0,0)) ≤ 10 := by
    change 4096 * (charge 2 1 (C.quad.digits (0,0)) + _) + _ + _ ≤ _ at hp
    omega
  norm_num [charge] at hl
  have ha : Carry.lift (X.1 0 0) = 1536 := by decide +kernel
  have hb : Carry.lift (X.1 1 0) = 512 := by decide +kernel
  have hh (i j : Fin 2) : tensor X C.quad.digits i j =
      coeff 4096 (C.quad.digits (0,0)) *
        (Carry.lift (X.1 i 0) * Carry.lift (X.1 j 0)) := by
    unfold tensor
    rw [Fintype.sum_unique]
    rfl
  norm_num [residual, delta, hh, ha, hb, coeff, Fin.sum_univ_one] at hsum
  constructor
  · intro h
    simp only [h, Pi.zero_apply] at hsum
    omega
  · omega

end FormalProof4FHE.LWE.GSWOneCircular.Mixed.Example
