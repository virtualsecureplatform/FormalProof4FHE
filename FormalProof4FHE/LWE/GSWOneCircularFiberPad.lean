import FormalProof4FHE.LWE.GSWOneCircularFiber

/-! # Combining paired parities with an independently generated complement -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Parity
open Prediction Restriction GSWSelfKey

variable {q n m r d l : ℕ} [NeZero q] (E : Fin d ⊕ Fin l ≃ Fin n)
  (e : Fin r ⊕ Fin r ≃ Fin d) (u v : Bits r) (χ : ProbComp (ZMod q))
  (K : Bits r → Bits l → BatchTranscript (ZMod q) n m → ProbComp Bool)

def complement (z : Bits r) (X : BatchTranscript (ZMod q) d m) : ProbComp Bool := do
  let b ← $ᵗ Bits l
  let B ← $ᵗ Masks q l m
  K z b (masks E (X.1,B), X.2 + vecMul (binaryEmbed b) B)

def twoStage := padWith e u v (complement E K)

theorem real_twoStage :
    evalDist (LearningWithErrors.realExperiment (binary r m χ) (twoStage E e u v K)) =
      evalDist (Pair.instanceDraw n m χ >>= fun x ↦
        K (sketch e u v ((join E Bool).symm x.1).1) ((join E Bool).symm x.1).2 x.2) := by
  unfold twoStage
  rw [realWith]
  simp only [Pair.instanceDraw, complement, bind_assoc, pure_bind]
  conv_rhs => rw [← split_draw (join E Bool)]
  refine evalDist_bind_congr' _ fun a ↦ ?_
  rw [rotate]
  refine evalDist_bind_congr' _ fun b ↦ ?_
  conv_rhs => rw [← split_draw (masks E)]
  refine evalDist_bind_congr' _ fun A ↦ ?_
  rw [evalDist_bind_bind_swap]
  refine evalDist_bind_congr' _ fun B ↦ ?_
  refine evalDist_bind_congr' _ fun f ↦ ?_
  rw [Equiv.symm_apply_apply, joined, add_right_comm]

local notation "Batch" => BatchTranscript (ZMod q) n m

theorem uniform_twoStage :
    evalDist (LearningWithErrors.randomExperiment (binary r m χ) (twoStage E e u v K)) =
      evalDist (do
        let a ← $ᵗ Bits r
        let b ← $ᵗ Bits l
        let X ← $ᵗ Batch
        K (publicBits u v a) b X) := by
  unfold twoStage
  rw [uniformWith]
  refine evalDist_bind_congr' _ fun a ↦ ?_
  unfold complement
  rw [evalDist_bind_bind_swap]
  refine evalDist_bind_congr' _ fun b ↦ ?_
  conv_lhs => rw [← split_draw (Equiv.refl (BatchTranscript (ZMod q) d m))]
  conv_rhs => rw [← split_draw (Equiv.refl Batch), ← split_draw (masks E)]
  refine evalDist_bind_congr' _ fun A ↦ ?_
  rw [evalDist_bind_bind_swap]
  refine evalDist_bind_congr' _ fun B ↦ ?_
  let P := Equiv.addRight (vecMul (binaryEmbed b) B)
  exact evalDist_bind_bijective_uniform_cross P P.bijective
    (fun y ↦ K (publicBits u v a) b (masks E (A,B),y))

end FormalProof4FHE.LWE.GSWOneCircular.Parity
