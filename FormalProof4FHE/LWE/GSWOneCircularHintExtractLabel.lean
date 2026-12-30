import FormalProof4FHE.LWE.GSWOneCircularSquarePadSecurity

/-! # Binary inner products with hidden randomness and finite disclosure -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.HintExtract
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction hiding fixed
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open StoredParity.Circuit.Correction.Worst.Padding
open FormalProof4FHE.BlockBinary

open TriangleCenter (yes)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open HighWord (hi)
open OneProduct (product)

/-! ## A sum bound for every fiber, including empty fibers -/

section

variable {A I O : Type}
  [Fintype A] [Nonempty A] [SampleableType A]
  [Fintype I]
  [Fintype O] [Nonempty O] [DecidableEq O] [SampleableType O]

theorem plain [Nonempty I] (H : A → I → O) (hh : LeftoverHash.IsTwoUniversal A I O H)
    (K : A × O → ProbComp Bool) :
    |(𝔼 i, 𝔼 a, yes (K (a,H a i))) - 𝔼 a, 𝔼 y, yes (K (a,y))| ≤
      Real.sqrt (Fintype.card O / (Fintype.card I:ℝ)) / 2 := by
  let _ : SampleableType I := SampleableType.ofFintype I
  have he := (abs_probOutput_toReal_sub_le_tvDist _ _).trans
    ((tvDist_bind_right_le K _ _).trans (LeftoverHash.leftover_hash_lemma H hh))
  simp only [LeftoverHash.hashed,LeftoverHash.ideal,bind_assoc,LawfulMonad.pure_bind,
    PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card,NativePad.avg_prod] at he
  rw [Finset.expect_comm]
  exact he

theorem fiber (H : A → I → O) (hh : LeftoverHash.IsTwoUniversal A I O H)
    (K : A × O → ProbComp Bool) :
    |∑ i, ((𝔼 a, yes (K (a,H a i))) - 𝔼 a, 𝔼 y, yes (K (a,y)))| ≤
      Real.sqrt (Fintype.card I) * (Real.sqrt (Fintype.card O)/2) := by
  cases isEmpty_or_nonempty I with
  | inl hi => simp
  | inr hi =>
    have hn : 0 < (Fintype.card I:ℝ) := by positivity
    have h := plain H hh K
    rw [← Finset.expect_const Finset.univ_nonempty
      (ι := I) (𝔼 a, 𝔼 y, yes (K (a,y))),← Finset.expect_sub_distrib,
      Fintype.expect_eq_sum_div_card,abs_div,abs_of_pos hn,div_le_iff₀ hn] at h
    refine h.trans_eq ?_
    rw [Real.sqrt_div (by positivity)]
    nth_rw 2 [← Real.sq_sqrt hn.le]
    field_simp

end

/-! ## Averaging the label masses -/

section
variable {I J : Type} [Fintype I] [Fintype J]

theorem weights (f : I → J) [DecidableEq J] :
    (∑ j, Real.sqrt (Fintype.card {i // f i = j})) ≤
      Real.sqrt (Fintype.card I) * Real.sqrt (Fintype.card J) := by
  have h : (∑ j, (Fintype.card {i // f i = j}:ℝ)) = (Fintype.card I:ℝ) := by
    simpa using Fintype.sum_fiberwise f (fun _ ↦ (1:ℝ))
  have hp := Real.sum_sqrt_mul_sqrt_le Finset.univ
    (fun j ↦ Nat.cast_nonneg (α := ℝ) (Fintype.card {i // f i = j}))
    (fun _ : J ↦ le_of_lt (zero_lt_one' ℝ))
  simpa [h] using hp

theorem accumulate [Nonempty I] [DecidableEq J] (f : I → J) (z : I → ℝ)
    (N : ℝ) (hN : 0 ≤ N) (h : ∀ j, |∑ i : {i // f i = j}, z i| ≤
      Real.sqrt (Fintype.card {i // f i = j}) * (Real.sqrt N / 2)) :
    |𝔼 i, z i| ≤ Real.sqrt (Fintype.card J * N / Fintype.card I) / 2 := by
  have hn : 0 < (Fintype.card I:ℝ) := by positivity
  rw [Fintype.expect_eq_sum_div_card,abs_div,abs_of_pos hn,← Fintype.sum_fiberwise f]
  have hs := (Finset.abs_sum_le_sum_abs _ Finset.univ).trans
    (Finset.sum_le_sum (fun j _ ↦ h j))
  rw [← Finset.sum_mul] at hs
  refine (div_le_div_of_nonneg_right
    (hs.trans (mul_le_mul_of_nonneg_right (weights f) (by positivity))) hn.le).trans_eq ?_
  rw [Real.sqrt_div (by positivity),Real.sqrt_mul (by positivity)]
  nth_rw 2 [← Real.sq_sqrt hn.le]
  field_simp

end

/-! ## A universal hash with a bounded label on the input -/

section

variable {A I O : Type}
  [Fintype A] [Nonempty A] [SampleableType A]
  [Fintype I]
  [Fintype O] [Nonempty O] [DecidableEq O] [SampleableType O]

variable [Nonempty I] {J : Type} [Fintype J]

theorem side (H : A → I → O) (hh : LeftoverHash.IsTwoUniversal A I O H)
    (f : I → J) (K : J → A × O → ProbComp Bool) :
    |(𝔼 i, 𝔼 a, yes (K (f i) (a,H a i))) - 𝔼 i, 𝔼 a, 𝔼 y, yes (K (f i) (a,y))| ≤
      Real.sqrt ((Fintype.card J:ℝ) * Fintype.card O / Fintype.card I) / 2 := by
  classical
  rw [← Finset.expect_sub_distrib]
  refine accumulate f _ _ (by positivity) (fun j ↦ ?_)
  let T := {i // f i = j}
  let H' : A → T → O := fun a i ↦ H a i.val
  have ht : LeftoverHash.IsTwoUniversal A T O H' :=
    fun i l he ↦ hh i.val l.val (fun h ↦ he (Subtype.ext h))
  simpa only [show ∀ i : {i // f i = j}, f i.val = j from fun i ↦ i.property,H',T] using fiber H' ht (K j)

end

/-! ## A binary inner product with injective hidden randomness -/

section

variable {q n : ℕ} [NeZero q] {X : Type}
local notation "V" => Fin n → ZMod q
local notation "G" => ZMod q
local notation "S" => Bits n

def combineRow (Z : S → X → G) (a : V) (i : S × X) :=
  binaryEmbed i.1 ⬝ᵥ a + Z i.1 i.2

omit [NeZero q] in
theorem plus_one (Z : S → X → G) (a : V) (i : S × X) (j : Fin n) (y : G) :
    combineRow Z (a + Pi.single j y) i =
      combineRow Z a i + if i.1 j then y else 0 := by
  rw [combineRow,combineRow,dotProduct_add,dotProduct_single,add_right_comm]
  cases h : i.1 j <;> simp [binaryEmbed,h]

theorem universal (Z : S → X → G) (hz : ∀ s, Function.Injective (Z s)) :
    LeftoverHash.IsTwoUniversal (V) (S × X) G (combineRow Z) := by
  intro x y hxy
  by_cases hs : x.1 = y.1
  · have h (a : V) : combineRow Z a x ≠ combineRow Z a y := by
      simp only [combineRow,hs]
      exact fun he ↦ hxy (Prod.ext hs (hz _ (add_left_cancel he)))
    simp [h]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hs
  let E := {a : V // combineRow Z a x = combineRow Z a y}
  let f : E × G → (V) := fun p ↦ p.1.val + Pi.single i p.2
  have hd (p : E × G) : combineRow Z (f p) x - combineRow Z (f p) y =
      if x.1 i then p.2 else -p.2 := by
    simp only [f,plus_one,p.1.property]
    cases a : x.1 i <;> cases b : y.1 i <;> simp [a,b] at hi ⊢
  have hf : Function.Injective f := by
    intro p r he
    have h := hd p
    rw [he,hd] at h
    have hb : p.2 = r.2 := by split at h <;> simpa using h.symm
    refine Prod.ext (Subtype.ext ?_) hb
    unfold f at he
    rw [hb] at he
    exact add_right_cancel he
  rw [← Fintype.card_subtype,← Fintype.card_prod]
  exact Fintype.card_le_of_injective f hf

end

end FormalProof4FHE.LWE.GSWOneCircular.HintExtract
