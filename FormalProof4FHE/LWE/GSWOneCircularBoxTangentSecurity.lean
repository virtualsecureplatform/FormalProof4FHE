import FormalProof4FHE.LWE.GSWOneCircularTapeAffineSecurity

/-! # A short independent outer product at fixed GSW secrets and errors -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.BoxTangent
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open ActiveSet (Full)
open DigitSlice (Observers)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FreeSet (aux rounds)
open IntervalTriangle (Table signals)

open PrecisionBudget (span)

open TapePrivacy (maskMean)

/-! ## Absorbing a binary translation in a short integer box -/

section

theorem ratio {d u l : ℕ} (hd : d ≤ u*l) :
    (2*u+2)^d ≤ (2*u+1)^d * 2^l := by
  have hs : (2*u+2)^u ≤ (2*u+1)^u * 2 := by
    have he := ShiftCover.room u 1 (by decide)
    simp only [ShiftCover.Roomy,ShiftCover.Box,Fintype.card_fun,Fintype.card_fin,mul_one] at he
    rw [show 2*u+2 = 1+(2*u+1) by omega,mul_comm _ 2]
    exact he
  have hh := Nat.pow_le_pow_left hs l
  rw [mul_pow,← pow_mul,← pow_mul] at hh
  generalize h : u*l = b at *
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [pow_add,pow_add,mul_right_comm _ _ (2^l)] at hh
  exact Nat.le_of_mul_le_mul_right
    ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : 2*u+1 ≤ 2*u+2) m)).trans hh)
      (by positivity)

end

section

variable (k : ℕ)
local notation "d" => aux k
local notation "R" => ZMod (modulus (FreeSet.index k))
local notation "V" => Fin (aux k) → ZMod (modulus (FreeSet.index k))
local notation "Ks" => Bits (aux k)

local notation "L" => span k

def radius := 8*(rounds k)^2

abbrev Draw := Fin d → Fin (2*radius k+1)

abbrev Extended := Fin d → Fin (2*radius k+2)

theorem cost (hr : 1 ≤ rounds k) : Fintype.card (Extended k) ≤ Fintype.card (Draw k) * (k+1) := by
  simp only [Extended,Draw,Fintype.card_fun,Fintype.card_fin]
  refine le_trans (ratio (l := L) ?_) (Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2
    (Nat.succ_ne_zero k)))
  rw [FreeSet.aux,radius]
  exact (Nat.mul_le_mul_left _ (FreeSet.above k hr)).trans (by ring_nf; exact le_rfl)

def small (v : Draw k) : V := fun i ↦ ((v i).val:R) - radius k

def extend (s : Ks) : Draw k ↪ Extended k where
  toFun v i := ⟨(v i).val + if s i then 0 else 1,by have := (v i).isLt; split <;> omega⟩
  inj' := by
    intro x y h
    funext i
    exact Fin.ext (Nat.add_right_cancel (congrArg Fin.val (congrFun h i)))

def candidate (v : Extended k) : V := fun i ↦ ((v i).val:R) - radius k - 1

theorem restore (s : Ks) (v : Draw k) :
    candidate k (extend k s v) + binaryEmbed s = small k v := by
  funext i
  have he : (extend k s v i).val = (v i).val + if s i then 0 else 1 := rfl
  cases h : s i <;> simp [candidate,small,he,binaryEmbed,h]
  ring

end

/-! ## Matching an outer product from any translate of the box -/

section

variable (k : ℕ)
local notation "V" => Fin (aux k) → ZMod (modulus (FreeSet.index k))
local notation "Ys" => Fin (Nat.choose (aux k) 2) → ZMod (modulus (FreeSet.index k))
local notation "Tr" => Table k
local notation "Ks" => Bits (aux k)
local notation "Z" => IntervalOrdinary.correction k
local notation "Test" => Table k → ProbComp Bool
local notation "a" => width (FreeSet.index k) - width (FreeSet.index k)/3
local notation "O" => Tangent.outer (width (FreeSet.index k) - width (FreeSet.index k)/3)

/-- Add products from an independent integer vector about a fixed center. -/
def shifted (b : V) (s : Ks) (f : Ys) (v : Draw k) : Ys :=
  f + (Z s + O (b + small k v))

def table (b : V) (v : Extended k) : Tr :=
  (Tangent.slope a (b + candidate k v),O (b + candidate k v))

theorem apply_shift (b : V) (s : Ks) (f : Ys) (v : Draw k) :
    shifted k b s f v = f + ProjectedTags.phase s (table k b (extend k s v)) := by
  let g := b + candidate k (extend k s v)
  have h := Tangent.phase a s g
  have he : g + binaryEmbed s = b + small k v := by simp only [g,add_assoc,restore]
  rw [he] at h
  unfold shifted
  refine congrArg (f+·) ?_
  change Triangle.signal a s + O (b + small k v) = O g - binaryEmbed s ᵥ* Tangent.slope a g
  rw [eq_sub_iff_add_eq,← h]
  abel

theorem covered (hr : 1 ≤ rounds k) (b : V) (F : Test) :
    TapeAffine.Covered (shifted k b) F (k+1) := by
  refine ⟨Extended k,inferInstance,cost k hr,table k b,fun s f ↦ ⟨extend k s,?_⟩⟩
  intro v
  rw [apply_shift]

end

/-! ## A conditional comparison for all tests and all centers -/

section
local notation "regular" => OuterLWE.Secure FreeSet.index aux
local notation "Test" i:arg => Table i → ProbComp Bool
local notation "V" i:arg => Fin (aux i) → ZMod (modulus (FreeSet.index i))
local notation "errs" i:arg => ProbComp.sampleIID (Nat.choose (aux i) 2) (narrow (FreeSet.index i))
local notation "ideal" i:arg => ($ᵗ Table i)
local notation "perturb" i:arg b:arg F:arg => TapeAffine.distance (narrow (FreeSet.index i)) (shifted i b) F
local notation "genuine" i:arg F:arg =>
  TapePrivacy.distance (narrow (FreeSet.index i)) (IntervalOrdinary.correction i) F

theorem secure (hl : regular) (P : Polynomial ℕ) :
    ∃ δ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
      ∀ᶠ i in atTop, 0 ≤ δ i ∧ ∀ (b : V i) (F : Test i), Mixture (signals i) F (P.eval i) →
        perturb i b F ≤ δ i := by
  obtain ⟨δ,hd,hp⟩ := TapeAffine.secure hl P (Polynomial.X+1)
  refine ⟨δ,hd,?_⟩
  filter_upwards [hp,FreeSet.growing.eventually (eventually_ge_atTop 1)] with i hi hr
  refine ⟨hi.1,fun b F hf ↦ hi.2 (Draw i) inferInstance inferInstance _ F hf ?_⟩
  rw [Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one]
  exact covered i hr b F

noncomputable def change (i : ℕ) (b : V i) (F : Test i) :=
  𝔼 v : Draw i, 𝔼 s, expectation (errs i) fun f ↦
    |maskMean s (f+IntervalOrdinary.correction i s) F - maskMean s (shifted i b s f v) F|

theorem close (i : ℕ) (b : V i) (F : Test i) :
    |genuine i F - change i b F| ≤ perturb i b F := by
  unfold TapeAffine.distance TapePrivacy.distance change
  rw [← Finset.expect_const (ι := Draw i) Finset.univ_nonempty
    (𝔼 s, expectation (errs i) fun f ↦
      |maskMean s (f+IntervalOrdinary.correction i s) F - score (ideal i) F|),
    ← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect fun v _ ↦ ?_)
  rw [← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect fun s _ ↦ ?_)
  refine (NativeAux.abs_average _ _ _).trans ?_
  unfold expectation
  refine Finset.sum_le_sum fun f _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [sub_sub_sub_cancel_left]

def Stable := ∀ P : Polynomial ℕ,
  ∃ δ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
    ∀ᶠ i in atTop, 0 ≤ δ i ∧ ∀ F : Test i, Mixture (signals i) F (P.eval i) →
      change i 0 F ≤ δ i

theorem triangle_iff (hl : regular) : IntervalTriangle.Private ↔ Stable := by
  rw [TapePrivacy.triangle_iff]
  constructor
  · intro ht P
    obtain ⟨δ,hd,hp⟩ := ht P
    obtain ⟨ε,he,hq⟩ := secure hl P
    refine ⟨_,negligible_ofReal_add hd he,?_⟩
    filter_upwards [hp,hq] with i hi hj
    refine ⟨add_nonneg hi.1 hj.1,fun F hf ↦ ?_⟩
    have hh := (close i 0 F).trans (hj.2 0 F hf)
    linarith [(abs_le.mp hh).1,hi.2 F hf]
  intro ht P
  obtain ⟨δ,hd,hp⟩ := ht P
  obtain ⟨ε,he,hq⟩ := secure hl P
  refine ⟨_,negligible_ofReal_add hd he,?_⟩
  filter_upwards [hp,hq] with i hi hj
  refine ⟨add_nonneg hi.1 hj.1,fun F hf ↦ ?_⟩
  have hh := (close i 0 F).trans (hj.2 0 F hf)
  linarith [(abs_le.mp hh).2,hi.2 F hf]

end

/-! ## The remaining outer-product comparison for the stored key -/

section
local notation "regular" => OuterLWE.Secure FreeSet.index aux
local notation "Test" i:arg => Table i → ProbComp Bool
local notation "V" i:arg => Fin (aux i) → ZMod (modulus (FreeSet.index i))
local notation "errs" i:arg => ProbComp.sampleIID (Nat.choose (aux i) 2) (narrow (FreeSet.index i))
local notation "ideal" i:arg => ($ᵗ Table i)
local notation "perturb" i:arg b:arg F:arg => TapeAffine.distance (narrow (FreeSet.index i)) (shifted i b) F

noncomputable def perturbed (i : ℕ) (b : V i) (F : Test i) :=
  𝔼 v : Draw i, 𝔼 s, expectation (errs i) fun f ↦ maskMean s (shifted i b s f v) F

noncomputable def gap (i : ℕ) (b : V i) (F : Test i) :=
  |score (IntervalTriangle.source i) F - perturbed i b F|

theorem averaged {A β C : Type} [Fintype A] [Fintype β] [Fintype C]
    [Nonempty A] [Nonempty β] (P : ProbComp C) (f : A → β → C → ℝ) (r : ℝ) :
    |(𝔼 a, 𝔼 b, expectation P (f a b)) - r| ≤
      𝔼 a, 𝔼 b, expectation P fun c ↦ |f a b c - r| := by
  conv_lhs => rw [← Finset.expect_const (ι := A) Finset.univ_nonempty r,← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect fun a _ ↦ ?_)
  conv_lhs => rw [← Finset.expect_const (ι := β) Finset.univ_nonempty r,← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect fun b _ ↦ ?_)
  simpa only [expectation_const] using NativeAux.abs_average P (f a b) (fun _ ↦ r)

theorem bound (i : ℕ) (b : V i) (F : Test i) :
    |IntervalTriangle.difference i F - gap i b F| ≤ perturb i b F := by
  unfold IntervalTriangle.difference gap
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [sub_sub_sub_cancel_left]
  exact averaged (errs i) (fun v s f ↦ maskMean s (shifted i b s f v) F) (score (ideal i) F)

theorem comparison (hl : regular) (P : Polynomial ℕ) (F : Observers) (hf : Small F P)
    (b : ∀ i, V i) :
    DigitSlice.Secure IntervalCover.noise F ↔
      negligible (fun i ↦ ENNReal.ofReal (gap i (b i) (IntervalTriangle.observer i (F i)))) := by
  rw [IntervalTriangle.comparison hl P F hf]
  obtain ⟨δ,hd,hp⟩ := secure hl (NativeTriangle.budget P)
  refine ActiveSet.negligible_iff hd ?_
  filter_upwards [hp] with i hi
  exact (bound _ _ _).trans (hi.2 (b i) _ (IntervalTriangle.efficient i P _ (hf i)))

theorem full_iff (hl : regular) : Full ↔
    ∀ (P : Polynomial ℕ) (F : Observers), Small F P →
      negligible (fun i ↦ ENNReal.ofReal (gap i 0 (IntervalTriangle.observer i (F i)))) :=
  ⟨fun hs P F hf ↦ (comparison hl P F hf 0).mp (hs P F hf),
    fun hs P F hf ↦ (comparison hl P F hf 0).mpr (hs P F hf)⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.BoxTangent
