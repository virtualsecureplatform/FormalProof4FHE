import FormalProof4FHE.LWE.GSWOneCircularBoxInteractionExpansion

/-! # Only the high-order terms in the outer-product comparison remain -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.BoxInteraction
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
open FreeSet (aux rounds)
open IntervalTriangle (Table signals)

open PrecisionBudget (span)
open SeedBudget (digits)

open ExactFamily (limit)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open TapePrivacy (maskMean)

open BoxTangent (Draw shifted)

/-! ## A growing interaction order has polynomial cost in the short box -/

section
local notation "w" i:arg => width (FreeSet.index i)
local notation "d" i:arg => aux i
local notation "Ks" i:arg => Bits (aux i)
local notation "Ys" i:arg => (Fin (Nat.choose (aux i) 2) → ZMod (modulus (FreeSet.index i)))
local notation "V" i:arg => Fin (aux i) → ZMod (modulus (FreeSet.index i))
local notation "rad" i:arg => BoxTangent.radius i
local notation "side" i:arg => (2*BoxTangent.radius i+1)
local notation "cap" b:arg => ((Polynomial.X+1)^(2*b+1) : Polynomial ℕ)

def bits (i : ℕ) := 5 + 2*(Nat.log 2 (rounds i)+1)

def orderAt (b i : ℕ) := b * span i / bits i

theorem includes (b i : ℕ) : limit b i ≤ orderAt b i := by
  apply (Nat.le_div_iff_mul_le (by unfold bits; omega : 0 < bits i)).mpr
  exact (Nat.mul_le_mul_left _ (show bits i ≤ digits i by unfold bits digits; omega)).trans
    (Nat.div_mul_le_self _ _)

theorem growing : Tendsto (orderAt 5) atTop atTop :=
  tendsto_atTop_mono (includes 5) ExactFamily.growing

theorem width_bound (i : ℕ) : side i ≤ 2^bits i := by
  have h := Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (rounds i)).le 2
  rw [bits, pow_add, mul_comm 2 (Nat.log _ _ + 1),pow_mul]
  have hh : 0 < (2^(Nat.log 2 (rounds i)+1))^2 := by positivity
  change (rounds i)^2 ≤ (2^(Nat.log 2 (rounds i)+1))^2 at h
  unfold BoxTangent.radius
  omega

theorem power (i b : ℕ) : (side i)^orderAt b i ≤ (i+1)^b := by
  refine (Nat.pow_le_pow_left (width_bound i) _).trans ?_
  rw [← pow_mul,mul_comm (bits i)]
  refine le_trans ?_ (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (Nat.succ_ne_zero i)) b)
  rw [← pow_mul,mul_comm (Nat.log _ _)]
  exact Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self _ _)

theorem affordable (i b : ℕ) (hr : 1 ≤ rounds i) :
    price (d i) (side i) (orderAt b i) ≤ (cap b).eval i := by
  have hc := BoxTangent.cost i hr
  simp only [BoxTangent.Extended,Draw,Fintype.card_fun,Fintype.card_fin] at hc
  refine Nat.le_of_mul_le_mul_right ((mass _ _).trans ?_) (by positivity)
  rw [Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one,
    pow_succ,two_mul b,pow_add,two_mul (orderAt b i),pow_add,mul_right_comm _ (i+1),
    mul_assoc ((i+1)^b * (i+1)^b)]
  exact Nat.mul_le_mul (Nat.mul_le_mul (power i b) (power i b)) hc

def center (i : ℕ) : Draw i := fun _ ↦ ⟨rad i,by omega⟩

theorem at_center (i : ℕ) (s : Ks i) (f : Ys i) :
    shifted i 0 s f (center i) = f + IntervalOrdinary.correction i s := by
  have hz : BoxTangent.small i (center i) = 0 := by
    funext c
    simp [BoxTangent.small,center]
  simp only [BoxTangent.shifted,hz,add_zero]
  have he : Tangent.outer (w i - w i/3) (0 : V i) = 0 := by
    funext c
    simp [Tangent.outer]
  rw [he,add_zero]

end

/-! ## The high-order remainder of the stored comparison -/

section
local notation "χ" i:arg => narrow (FreeSet.index i)
local notation "regular" => OuterLWE.Secure FreeSet.index aux
local notation "Test" i:arg => Table i → ProbComp Bool
local notation "Ks" i:arg => Bits (aux i)
local notation "Z" i:arg => IntervalOrdinary.correction i
local notation "errs" i:arg => ProbComp.sampleIID (Nat.choose (aux i) 2) (narrow (FreeSet.index i))
local notation "ideal" i:arg => ($ᵗ Table i)
local notation "perturb" i:arg b:arg F:arg => TapeAffine.distance (narrow (FreeSet.index i)) (shifted i b) F
local notation "cap" b:arg => ((Polynomial.X+1)^(2*b+1) : Polynomial ℕ)
local notation "actual" i:arg F:arg => IntervalTriangle.difference i F
local notation "read" i:arg F:arg => IntervalTriangle.observer i F

noncomputable def response (i : ℕ) (F : Test i) (v : Draw i) :=
  (𝔼 s, expectation (errs i) fun f ↦ maskMean s (BoxTangent.shifted i 0 s f v) F) -
    score (ideal i) F

theorem zero (i : ℕ) (F : Test i) :
    actual i F = |response i F (center i)| := by
  change |score (PackedTriangle.source (χ i) (Z i)) F - score (ideal i) F| = _
  simp only [response,at_center,FirstParity.marginal,TapePrivacy.score_eq]

theorem typical (i : ℕ) (F : Test i) :
    (𝔼 v, |response i F v|) ≤ perturb i 0 F := by
  refine Finset.expect_le_expect fun v _ ↦ ?_
  unfold response
  conv_lhs => rw [← Finset.expect_const (ι := Ks i) Finset.univ_nonempty (score (ideal i) F),
    ← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect fun s _ ↦ ?_)
  simpa only [expectation_const] using NativeAux.abs_average (errs i)
    (fun f ↦ maskMean s (BoxTangent.shifted i 0 s f v) F) (fun _ ↦ score (ideal i) F)

noncomputable def residual (i b : ℕ) (F : Test i) :=
  |response i F (center i) - lower (orderAt b i) (center i) (response i F)|

theorem bound (i b : ℕ) (hr : 1 ≤ rounds i) (F : Test i) :
    |actual i F - residual i b F| ≤ (((cap b).eval i:ℕ):ℝ) * perturb i 0 F := by
  rw [zero,residual]
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [sub_sub_cancel]
  refine (estimate _ _ _).trans ?_
  exact mul_le_mul (Nat.cast_le.mpr (affordable i b hr)) (typical i F)
    (Finset.expect_nonneg fun _ _ ↦ abs_nonneg _) (Nat.cast_nonneg _)

theorem comparison (hl : regular) (P : Polynomial ℕ) (F : ∀ i, Test i)
    (hf : ∀ i, Mixture (signals i) (F i) (P.eval i)) (b : ℕ) :
    negligible (fun i ↦ ENNReal.ofReal (actual i (F i))) ↔
      negligible (fun i ↦ ENNReal.ofReal (residual i b (F i))) := by
  obtain ⟨δ,hd,hp⟩ := BoxTangent.secure hl P
  refine ActiveSet.negligible_iff (scaled (cap b) hd) ?_
  filter_upwards [hp,FreeSet.growing.eventually (eventually_ge_atTop 1)] with i hi hr
  exact (bound i b hr _).trans (mul_le_mul_of_nonneg_left (hi.2 0 _ (hf i)) (Nat.cast_nonneg _))

theorem stored_iff (hl : regular) (P : Polynomial ℕ) (F : Observers) (hf : Small F P) (b : ℕ) :
    DigitSlice.Secure IntervalCover.noise F ↔
      negligible (fun i ↦ ENNReal.ofReal (residual i b (read i (F i)))) :=
  (IntervalTriangle.comparison hl P F hf).trans
    (comparison hl (NativeTriangle.budget P) (fun i ↦ read i (F i))
      (fun i ↦ IntervalTriangle.efficient i P _ (hf i)) b)

theorem stored (hl : regular) (P : Polynomial ℕ) (F : Observers) (hf : Small F P) (b : ℕ)
    (hv : ∀ᶠ i in atTop, Local (orderAt b i) (response i (read i (F i)))) :
    DigitSlice.Secure IntervalCover.noise F := by
  apply (stored_iff hl P F hf b).mpr
  refine negligible_of_eventuallyLE ?_ negligible_zero
  filter_upwards [hv] with i hi
  simp [residual,recover _ hi]

end

end FormalProof4FHE.LWE.GSWOneCircular.BoxInteraction
