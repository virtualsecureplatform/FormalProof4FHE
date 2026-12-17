import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutOuterSensitivity

/-! # Projecting binary LWE to a smaller mask with unchanged gate count -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
open GSWSelfKey GSWSampling Prediction Restriction Extrapolate
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Tangent.Clique.Direct.MaskCell.Block (Dimension.same Dimension.test)
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

variable {q n d m w : ℕ} [NeZero q] (e : Fin d ⊕ Fin (n-d) ≃ Fin n)
  (χ : ProbComp (ZMod q))
local notation "BigBatch" => BatchTranscript (ZMod q) n m
local notation "SubBatch" => BatchTranscript (ZMod q) d m

def cropBatch (X : BigBatch) : SubBatch := (fun i ↦ X.1 (e (.inl i)),X.2)

omit [NeZero q] in
theorem crop_gates {f : SubBatch → Bool} {b : ℕ} (hf : Builds (batch q d m w) {f} b) :
    Builds (batch q n m w) {f ∘ cropBatch e} b := by
  have hh : Builds (batch q n m w) (pull (cropBatch e) (batch q d m w)) 0 := by
    apply Builds.wires
    rintro _ ⟨_,⟨⟨_|i,j,u⟩,rfl⟩,rfl⟩
    · exact ⟨(none,j,u),rfl⟩
    exact ⟨(some (e (.inl i)),j,u),rfl⟩
  simpa only [pull,Set.image_singleton,zero_add] using! hh.series (hf.subst (cropBatch e))

def cropRead (f : SubBatch → Bool) (t : Bits (n-d)) (X : SubBatch) : ProbComp Bool := do
  let B ← $ᵗ Masks q (n-d) m
  return f (X.1, X.2 + vecMul (binaryEmbed t) B)

theorem crop_test (f : SubBatch → Bool) (X : SubBatch) :
    Dimension.test e (f ∘ cropBatch e) X =
      (($ᵗ Bits (n-d)) >>= fun t ↦ cropRead (n := n) f t X) := by
  have he (B : Masks q (n-d) m) : (fun i ↦ masks e (X.1,B) (e (.inl i))) = X.1 := by
    funext i
    funext u
    change Sum.elim (fun j ↦ X.1 j) (fun j ↦ B j) (e.symm (e (.inl i))) u = _
    rw [Equiv.symm_apply_apply]
    rfl
  simp only [Dimension.test,Prefix.padWith,Function.comp_apply,cropBatch,he,cropRead]

theorem crop_zero (f : SubBatch → Bool) (X : SubBatch) :
    evalDist (cropRead (n := n) f (fun _ ↦ false) X) = evalDist (pure (f X) : ProbComp Bool) := by
  have hz : (binaryEmbed (fun _ : Fin (n-d) ↦ false) : Fin (n-d) → ZMod q) = 0 := by
    funext i
    simp [binaryEmbed]
  simp only [cropRead,hz,zero_vecMul,add_zero,Prod.mk.eta]
  exact SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero _ (by simp) _

theorem crop_hide (f : SubBatch → Bool) (t : Bits (n-d)) (ht : t ≠ fun _ ↦ false)
    (X : SubBatch) :
    evalDist (cropRead (n := n) f t X) = evalDist (cropRead (n := n) f t (X.1,0)) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ht
  let R : Masks q (n-d) m := fun j ↦ if j = i then X.2 else 0
  have he : vecMul (binaryEmbed t) R = X.2 := by
    funext u
    rw [vecMul,dotProduct,Finset.sum_eq_single i]
    · simp [R,binaryEmbed,Bool.eq_true_of_not_eq_false hi]
    · intro j _ hj
      simp [R,hj]
    simp
  unfold cropRead
  conv_rhs => rw [← evalDist_bind_bijective_uniform_cross (Equiv.addLeft R)
    (Equiv.addLeft R).bijective]
  simp only [Equiv.coe_addLeft,vecMul_add,he,zero_add]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
