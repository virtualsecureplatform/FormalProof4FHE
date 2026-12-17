import FormalProof4FHE.LWE.GSWOneCircularFractionBound

/-! # A mask separating the two-digit and high-only certificate tests -/

namespace FormalProof4FHE.LWE.GSWOneCircular.Fraction.Example

def X : BatchTranscript (ZMod 4096) 2 1 :=
  (Matrix.of fun i _ ↦ if i = 0 then 1024 else 512, 0)

def witness : Certificate 2 1 where
  digits := fun _ ↦ ⟨0, 1⟩
  diag := fun i ↦ if i = 0 then 1048576 else 262144
  skew := fun i j ↦ if i = 0 ∧ j = 1 then -524288 else 0
  shift := 0

theorem passes : Pass X witness 0 1 256 1 16 := by
  unfold Pass
  simp only [Fin.sum_univ_two]
  decide +kernel

theorem high_fails (C : Certificate 2 1) (h : ∀ t, (C.digits t).low = 0) :
    ¬Pass X C 0 1 256 1 16 := by
  intro hp
  unfold Pass at hp
  simp only [Fin.sum_univ_two] at hp
  have hsum : (delta X C 0 1 256 0 1).natAbs + (delta X C 0 1 256 1 0).natAbs ≤ 65536 := by
    omega
  have ha : Carry.lift (X.1 0 0) = 1024 := by decide +kernel
  have hb : Carry.lift (X.1 1 0) = 512 := by decide +kernel
  have hh (i j : Fin 2) : tensor X C.digits i j =
      (4096 * (C.digits (0, 0)).high) *
        (Carry.lift (X.1 i 0) * Carry.lift (X.1 j 0)) := by
    unfold tensor
    let _ : Unique (Index 1) := ⟨⟨(0, 0)⟩, fun x ↦ Subsingleton.elim x _⟩
    rw [Fintype.sum_unique]
    change coeff 4096 (C.digits (0, 0)) * _ = _
    simp only [coeff, h, add_zero, Nat.cast_ofNat]
    rfl
  norm_num [delta, hh, ha, hb] at hsum
  omega

end FormalProof4FHE.LWE.GSWOneCircular.Fraction.Example
