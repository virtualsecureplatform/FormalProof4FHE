import FormalProof4FHE.LWE.GSWOneCircularStoredParityEquation

/-! # Polynomial losses in both directions for the exact public equation -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Equation.Gates
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)
open Digits.Carry (edit truncate block unroll roll Offset IndexAt)
open scoped Classical

variable (k : ℕ) {f : View k → Bool} {P : Polynomial ℕ}
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "j₀" => Swap.first k
local notation "W" => width k
local notation "read" => unpack (native k) (publicSamples k)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)

theorem add (hf : Builds (wires k) {f} (P.eval k)) (c : R) :
    Builds (wires k) {f ∘ edit k (fun b ↦ b+c)} ((queryPoly P).eval k) := by
  rw [query_eval]
  have h := Correction.translate (native k) (publicSamples k)
    (show modulus k = 2^W by unfold modulus; rfl) f hf (0,Pi.single j₀ c)
  have he (v : View k) : edit k (fun b ↦ b+c) v = save (read v + (0,Pi.single j₀ c)) := by
    apply congrArg (storeTranscript (native k))
    refine Prod.ext (by simp) ?_
    funext j
    by_cases hj : j = j₀
    · subst j; simp
    simp [hj]
  simp only [Function.comp_def,he]
  exact h.budget (Nat.le_succ _)

theorem clip : Builds (wires k) (pull (edit k (truncate k)) (wires k)) 0 := by
  let z := fun v : View k ↦ ((read v).1,
    Function.update (read v).2 j₀ (truncate k ((read v).2 j₀)))
  have he : pull (edit k (truncate k)) (wires k) = pull z (batch (modulus k) N M W) := by
    unfold Circuit.wires stored pull edit z
    rw [Set.image_image]
    simp only [Function.comp_def,readView_storeTranscript]
  rw [he]
  unfold pull batch
  rw [← Set.range_comp]
  have hc (a : Index N M W) : Builds (wires k) {bit a ∘ z} 0 := by
    rcases a with ⟨_|i,j,u⟩
    · by_cases hj : j = j₀
      · subst j
        by_cases hu : Carry.bits k ≤ u.val
        · apply Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.single
          refine ⟨_,⟨(none,j₀,u),rfl⟩,?_⟩
          simp only [Function.comp_def,z,bit,Function.update_self,Carry.wire,hu,ite_true,unpack]
        simp only [Function.comp_def,z,bit,Function.update_self,Carry.wire,hu,ite_false]
        exact .constant _ _
      apply Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.single
      refine ⟨_,⟨(none,j,u),rfl⟩,?_⟩
      simp only [Function.comp_def,z,bit,Function.update_of_ne hj,unpack]
    · exact Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.single ⟨_,⟨(some i,j,u),rfl⟩,rfl⟩
  simpa only [mul_zero] using! bank _ hc

theorem compose (g h : R → R) :
    edit k (g ∘ h) = edit k g ∘ edit k h := by
  funext v
  simp [edit,unpack,readView_storeTranscript]

theorem clipped {b : ℕ} (hf : Builds (wires k) {f} b) :
    Builds (wires k) {f ∘ edit k (truncate k)} b := by
  have h := hf.subst (edit k (truncate k))
  rw [show pull (edit k (truncate k)) {f} = {f ∘ edit k (truncate k)}
    from Set.image_singleton] at h
  simpa only [zero_add] using! Builds.series (clip k) h

theorem undo (hf : Builds (wires k) {f} (P.eval k)) (i : IndexAt k) :
    Builds (wires k) {f ∘ edit k (roll k i)} ((queryPoly (queryPoly P)).eval k) := by
  let c := -(↑(i.val * block k) : R)
  have he : roll k i = (fun b ↦ b+c) ∘ truncate k ∘ (fun b ↦ b+↑(block k)) := rfl
  rw [he,compose,compose,← Function.comp_assoc,← Function.comp_assoc]
  exact add k (P := queryPoly P) (clipped k (add k hf c)) (↑(block k))

def HardEquation : Prop :=
  ∀ (B : Polynomial ℕ) (F : ∀ j, Guess j),
    (∀ j i, Builds (wires j) {fun x ↦ F j x i} (B.eval j)) →
    negligible (fun j ↦ ENNReal.ofReal (success j (F j)))

theorem forward_size (F : Guess k) (t : Offset k) (i : Fin N)
    (hf : Builds (wires k) {fun x ↦ F x i} (P.eval k)) :
    Builds (wires k) {fun x ↦ forward k F t x i} ((queryPoly P).eval k) := by
  unfold forward unroll
  simp only [Function.comp_apply]
  simpa only [Function.comp_def] using! add k (P := P) (f := fun x ↦ F x i) hf (↑t.val - (↑(block k) : R))

theorem to_original (h : HardEquation) : OneWay := by
  intro B F hf
  choose t ht using fun j ↦ choose_forward j (F j)
  have he := h (queryPoly B) (fun j ↦ forward j (F j) (t j))
    (fun j i ↦ forward_size j (F j) (t j) i (hf j i))
  refine negligible_of_eventuallyLE ?_ (negligible_polynomial_mul he (2*(size+2)))
  filter_upwards [Filter.eventually_ge_atTop 1] with j hj
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have heval : (((2*(size+2) : Polynomial ℕ).eval j : ℕ) : ℝ) =
      2 * (dimension j + 2 : ℝ) := by
    simp only [Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_ofNat,
      size_eq,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
  rw [heval]
  exact ENNReal.ofReal_le_ofReal (ht j hj)

theorem from_original (h : OneWay) : HardEquation := by
  intro B F hf
  choose i hi using fun j ↦ choose_reverse j (F j)
  have he := h (queryPoly (queryPoly B)) (fun j ↦ reverse j (F j) (i j))
    (fun j l ↦ undo j (hf j l) (i j))
  refine negligible_of_eventuallyLE ?_ (negligible_polynomial_mul he (size+2))
  filter_upwards [Filter.eventually_ge_atTop 1] with j hj
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  simp only [Polynomial.eval_add,Polynomial.eval_ofNat,size_eq,Nat.cast_add,Nat.cast_ofNat]
  exact ENNReal.ofReal_le_ofReal (hi j hj)

theorem oneWay_iff : OneWay ↔ HardEquation := ⟨from_original,to_original⟩

theorem circular_iff (hl : Hard dimension) : Circular ↔ HardEquation :=
  (circular_iff_oneWay hl).trans oneWay_iff

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Equation.Gates
