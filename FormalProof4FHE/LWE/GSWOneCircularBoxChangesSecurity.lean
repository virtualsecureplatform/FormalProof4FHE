import FormalProof4FHE.LWE.GSWOneCircularBoxInteractionSecurity

/-! # Arbitrary changes of a few coordinates in the independent outer product -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.BoxChanges
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open DigitSlice (Observers)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FreeSet (aux)
open IntervalTriangle (Table signals)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open TapePrivacy (maskMean)

open BoxTangent (Draw shifted)

open BoxInteraction (orderAt affordable)

/-! ## How many inputs can reach a fixed point after a few changes -/

section
variable {d q : ℕ}
local notation "Inputs" => Fin d → Fin q
local notation "SetN" => Finset (Fin d)
local notation "Fun" => (Fin d → Fin q) → ℝ
local notation "whole" => (Finset.univ : Finset (Fin d))

def changed (x y : Inputs) := Finset.univ.filter (fun i ↦ x i ≠ y i)

theorem fixed (X : Finset (Inputs)) (y : Inputs) (T : SetN) :
    (X.filter (fun x ↦ changed x y = T)).card ≤ q^T.card := by
  let S := X.filter (fun x ↦ changed x y = T)
  let g : S → (T → Fin q) := fun x i ↦ x.val i.val
  have he (x : S) (i : Fin d) (hi : i ∉ T) : x.val i = y i := by
    by_contra h
    apply hi
    rw [← (Finset.mem_filter.mp x.property).2]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
  have hg : Function.Injective g := by
    intro x z h
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ T
    · exact congrFun h ⟨i,hi⟩
    exact (he x i hi).trans (he z i hi).symm
  simpa only [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin] using
    Fintype.card_le_of_injective _ hg

theorem count (y : Inputs) (r : ℕ) (X : Finset (Inputs))
    (hX : ∀ x ∈ X, (changed x y).card ≤ r) : X.card ≤ BoxInteraction.price d q r := by
  have h : Set.MapsTo (fun x ↦ changed x y) ↑X ↑((whole).powerset) :=
    fun _ _ ↦ Finset.mem_powerset.mpr (Finset.subset_univ _)
  rw [Finset.card_eq_sum_card_fiberwise h,BoxInteraction.price]
  refine Finset.sum_le_sum fun T _ ↦ ?_
  split
  · exact fixed X y T
  next ht =>
    rw [Nat.le_zero,Finset.card_eq_zero,Finset.filter_eq_empty_iff]
    intro x hx he
    exact ht (he ▸ hX x hx)

theorem adaptive (r : ℕ) (g : (Inputs) → (Inputs))
    (hg : ∀ x, (changed x (g x)).card ≤ r) (F : Fun) :
    (𝔼 x, |F (g x)|) ≤ (BoxInteraction.price d q r:ℝ) * 𝔼 x, |F x| := by
  rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [← Finset.sum_fiberwise Finset.univ g (fun x ↦ |F (g x)|),Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  let S := Finset.univ.filter (fun x ↦ g x = y)
  have he (x : Inputs) (hx : x ∈ S) : g x = y := (Finset.mem_filter.mp hx).2
  have hc : S.card ≤ BoxInteraction.price d q r := count y r S
    (fun x hx ↦ (he x hx) ▸ hg x)
  calc
    _ = ∑ _x ∈ S, |F y| := Finset.sum_congr rfl (fun x hx ↦ by rw [he x hx])
    _ = (S.card:ℝ) * |F y| := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (abs_nonneg _)

end

/-! ## Changes chosen from the whole secret, error tape and auxiliary vector -/

section
local notation "χ" i:arg => narrow (FreeSet.index i)
local notation "d" i:arg => aux i
local notation "regular" => OuterLWE.Secure FreeSet.index aux
local notation "Test" i:arg => Table i → ProbComp Bool
local notation "Ks" i:arg => Bits (aux i)
local notation "Ys" i:arg => (Fin (Nat.choose (aux i) 2) → ZMod (modulus (FreeSet.index i)))
local notation "V" i:arg => Fin (aux i) → ZMod (modulus (FreeSet.index i))
local notation "ideal" i:arg => ($ᵗ Table i)
local notation "perturb" i:arg b:arg F:arg => TapeAffine.distance (narrow (FreeSet.index i)) (shifted i b) F
local notation "side" i:arg => (2*BoxTangent.radius i+1)
local notation "cap" b:arg => ((Polynomial.X+1)^(2*b+1) : Polynomial ℕ)
local notation "Update" i:arg =>
  Bits (aux i) → (Fin (Nat.choose (aux i) 2) → ZMod (modulus (FreeSet.index i))) →
  Draw i → Draw i

def Moves (i r : ℕ) (g : Update i) :=
  ∀ s f v, (changed v (g s f v)).card ≤ r

def edited (i : ℕ) (b : V i) (g : Update i) (s : Ks i) (f : Ys i) (v : Draw i) :=
  BoxTangent.shifted i b s f (g s f v)

theorem bound (i r : ℕ) (b : V i) (F : Test i) {g : Update i} (hg : Moves i r g) :
    TapeAffine.distance (χ i) (edited i b g) F ≤
      (BoxInteraction.price (d i) (side i) r:ℝ)*perturb i b F := by
  unfold TapeAffine.distance
  conv_lhs => rw [Finset.expect_comm]
  conv_rhs => rw [Finset.expect_comm,Finset.mul_expect]
  refine Finset.expect_le_expect fun s _ ↦ ?_
  rw [← HelperEntropy.exchange,← HelperEntropy.exchange,← expectation_const_mul]
  unfold expectation
  refine Finset.sum_le_sum fun f _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  exact adaptive r (g s f) (hg s f) (fun x ↦
    maskMean s (BoxTangent.shifted i b s f x) F - score (ideal i) F)

theorem secure (hl : regular) (P : Polynomial ℕ) (a : ℕ) :
    ∃ δ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
      ∀ᶠ i in atTop, 0 ≤ δ i ∧ ∀ (b : V i) (F : Test i) (g : Update i),
        Mixture (signals i) F (P.eval i) → Moves i (orderAt a i) g →
          TapeAffine.distance (χ i) (edited i b g) F ≤ δ i := by
  obtain ⟨δ,hd,hp⟩ := BoxTangent.secure hl P
  refine ⟨_,scaled (cap a) hd,?_⟩
  filter_upwards [hp,FreeSet.growing.eventually (eventually_ge_atTop 1)] with i hi hr
  have h0 := hi.1
  refine ⟨by positivity,fun b F g hf hg ↦ ?_⟩
  exact (bound i _ b F hg).trans (mul_le_mul (Nat.cast_le.mpr (affordable i a hr))
    (hi.2 b F hf) (Finset.expect_nonneg fun _ _ ↦ Finset.expect_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _)) (Nat.cast_nonneg _))

end

/-! ## Reaching a conditional gap from every point of the short box -/

section
local notation "χ" i:arg => narrow (FreeSet.index i)
local notation "d" i:arg => aux i
local notation "regular" => OuterLWE.Secure FreeSet.index aux
local notation "Test" i:arg => Table i → ProbComp Bool
local notation "Ks" i:arg => Bits (aux i)
local notation "Ys" i:arg => (Fin (Nat.choose (aux i) 2) → ZMod (modulus (FreeSet.index i)))
local notation "ideal" i:arg => ($ᵗ Table i)
local notation "genuine" i:arg F:arg =>
  TapePrivacy.distance (narrow (FreeSet.index i)) (IntervalOrdinary.correction i) F
local notation "read" i:arg F:arg => IntervalTriangle.observer i F
local notation "Update" i:arg =>
  Bits (aux i) → (Fin (Nat.choose (aux i) 2) → ZMod (modulus (FreeSet.index i))) →
  Draw i → Draw i
local notation "actualZ" i:arg s:arg f:arg F:arg =>
  maskMean s (f + IntervalOrdinary.correction i s) F

def Reaches (i r : ℕ) (F : Test i) :=
  ∀ (s : Ks i) (f : Ys i) (v : Draw i), ∃ y : Draw i, (changed v y).card ≤ r ∧
    |actualZ i s f F - score (ideal i) F| ≤
      |maskMean s (BoxTangent.shifted i 0 s f y) F - score (ideal i) F|

theorem finite (i r : ℕ) (F : Test i) (hr : Reaches i r F) :
    ∃ g : Update i, Moves i r g ∧ genuine i F ≤ TapeAffine.distance (χ i) (edited i 0 g) F := by
  choose g hg hf using hr
  refine ⟨g,hg,?_⟩
  unfold TapeAffine.distance
  rw [← Finset.expect_const (ι := Draw i) Finset.univ_nonempty (genuine i F)]
  refine Finset.expect_le_expect fun v _ ↦ Finset.expect_le_expect fun s _ ↦ ?_
  unfold expectation
  exact Finset.sum_le_sum fun f _ ↦ mul_le_mul_of_nonneg_left (hf s f v) ENNReal.toReal_nonneg

theorem conditional (hl : regular) (P : Polynomial ℕ) (F : ∀ i, Test i)
    (hf : ∀ i, Mixture (signals i) (F i) (P.eval i)) (a : ℕ)
    (hv : ∀ᶠ i in atTop, Reaches i (orderAt a i) (F i)) :
    negligible (fun i ↦ ENNReal.ofReal (genuine i (F i))) := by
  obtain ⟨δ,hd,hp⟩ := secure hl P a
  refine negligible_of_eventuallyLE ?_ hd
  filter_upwards [hp,hv] with i hi he
  obtain ⟨g,hg,hg'⟩ := finite i _ _ he
  exact ENNReal.ofReal_le_ofReal (hg'.trans (hi.2 0 _ g (hf i) hg))

theorem stored (hl : regular) (P : Polynomial ℕ) (F : Observers) (hf : Small F P) (a : ℕ)
    (hv : ∀ᶠ i in atTop, Reaches i (orderAt a i) (read i (F i))) :
    DigitSlice.Secure IntervalCover.noise F := by
  apply (IntervalTriangle.comparison hl P F hf).mpr
  refine negligible_of_le ?_ (conditional hl (NativeTriangle.budget P)
    (fun i ↦ read i (F i)) (fun i ↦ IntervalTriangle.efficient i P _ (hf i)) a hv)
  exact fun _ ↦ ENNReal.ofReal_le_ofReal
    ((TableMoment.marginal _ _ _).trans (TapePrivacy.controls _ _ _))

def Certificate (i r : ℕ) (F : Test i) :=
  ∀ (s : Ks i) (f : Ys i), ∃ S : Finset (Fin (d i)), S.card ≤ r ∧
    ∀ y : Draw i, (∀ j ∈ S, y j = BoxInteraction.center i j) →
      actualZ i s f F = maskMean s (BoxTangent.shifted i 0 s f y) F

theorem reaches (i r : ℕ) (F : Test i) (hc : Certificate i r F) : Reaches i r F := by
  intro s f v
  obtain ⟨S,hs,hf⟩ := hc s f
  let y : Draw i := fun j ↦ if j ∈ S then BoxInteraction.center i j else v j
  refine ⟨y,?_,?_⟩
  · refine (Finset.card_le_card ?_).trans hs
    intro j hj
    by_contra he
    exact (Finset.mem_filter.mp hj).2 (by simp [y,he])
  exact (congrArg (fun x ↦ |x-score (ideal i) F|) (hf y (fun j hj ↦ by simp [y,hj]))).le

end

end FormalProof4FHE.LWE.GSWOneCircular.BoxChanges
