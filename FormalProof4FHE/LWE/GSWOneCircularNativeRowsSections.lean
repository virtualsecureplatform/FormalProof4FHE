import FormalProof4FHE.LWE.GSWOneCircularNativeRowsMoment

/-! # Comparison with the exterior of the mask fixed -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeRows
open Prediction NativeMoment
open NativeCube (Balanced mean_power)
open NativeBias (sampleAt table_add)
open LeftoverHash (binarySubsetSum)

section

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open HelperEntropy
open NativeHints
open NativeAux

open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Mini.Remix (atRoot smaller)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "Obs" => HelperEntropy.Observation k
local notation "im" => HelperEntropy.Image k

local notation "idx" => atRoot k
local notation "D" => dimension (atRoot k)
local notation "R" => (count (atRoot k)+count (atRoot k))
local notation "V" => ZMod (modulus (atRoot k))
local notation "Q" => ZMod (modulus k)
local notation "Tmat" => Fin N → HelperEntropy.Image k
local notation "Low" => Matrix (Fin N) (Fin M) (ZMod (padding k))
local notation "Seeds" => Fin M → Bits D × (Fin R → V) × (Fin R → V)

open IntervalCover.Circuit.Gates.Decode (queryPoly)
open Extrapolate (score)

local notation "MapX" => (Fin N → HelperEntropy.Image k) → HelperEntropy.Image k →
  HelperEntropy.Observation k
local notation "Mask" => PlantedMasks.Mask k
local notation "Body" => Fin (count k) → ZMod (modulus k)
local notation "GroupN" => Finset (Fin (dimension k))
local notation "Scores" => HelperEntropy.Observation k → Bits (dimension k) → ℝ
local notation "ScaleOK" => (atRoot k ≤ k)
open NativeBias (simulate shortMask takeRows)

def publicMask (I : GroupN) (A : Mask) : Mask :=
  Matrix.of fun i j ↦ if i ∈ I then (modulus idx : Q) * A i j else A i j

def Local (Y : MapX) :=
  ∀ (I : GroupN) (T T' : Tmat) (z : im), (∀ i ∉ I, T i = T' i) →
    publicMask k I (Y T z).1 = publicMask k I (Y T' z).1 ∧ (Y T z).2 = (Y T' z).2

theorem mask_add (I : GroupN) (A B : Mask) :
    publicMask k I (A+B) = publicMask k I A + publicMask k I B := by
  ext i j
  simp only [publicMask,Matrix.of_apply,Matrix.add_apply]
  split <;> simp [mul_add]

theorem short_row (x : Seeds) (T T' : Tmat) (i : Fin N) (hi : T i = T' i) (j : Fin M) :
    shortMask (takeRows k) x T i j = shortMask (takeRows k) x T' i j := by
  let r := fun (U : Tmat) ↦
    ((∑ l, if (x j).1 l then (fun h ↦ U h l) else 0) i) + NativeBias.errors (takeRows k) x i j
  change r T = r T'
  simp only [r,Finset.sum_apply,ite_apply,Pi.zero_apply,hi]

theorem low_row (hk : ScaleOK) (a : ZMod (padding k)) (x : V) :
    (modulus idx : Q) * ((a.val:Q) + ↑(padding k * x.val)) =
    (modulus idx : Q) * (a.val:Q) := by
  have hz : (modulus idx : Q)*(padding k : Q) = 0 := by
    rw [← Nat.cast_mul,mul_comm,← modulus_split k hk,ZMod.natCast_self]
  rw [mul_add,Nat.cast_mul,← mul_assoc _ (padding k : Q),hz,zero_mul,add_zero]

theorem sliced (hk : ScaleOK) (c : Low) (x : Seeds) (I : GroupN) (T T' : Tmat)
    (he : ∀ i ∉ I, T i = T' i) :
    publicMask k I (HelperEntropy.join (modulus k) c (shortMask (takeRows k) x T)) =
      publicMask k I (HelperEntropy.join (modulus k) c (shortMask (takeRows k) x T')) := by
  ext i j
  simp only [publicMask,HelperEntropy.join,Matrix.of_apply]
  split
  · rw [low_row k hk,low_row k hk]
  · rename_i hi
    rw [short_row k x T T' i (he i hi) j]

theorem local_sim (hk : ScaleOK) (c : Low) (x : Seeds) (e : Body) (w : Obs) :
    Local k (fun T z ↦ simulate k hk c x T e z + w) := by
  intro I T T' z he
  refine ⟨?_,rfl⟩
  change publicMask k I ((simulate k hk c x T e z).1 + w.1) =
    publicMask k I ((simulate k hk c x T' e z).1 + w.1)
  rw [mask_add,mask_add]
  exact congrArg (· + publicMask k I w.1) (sliced k hk c x I T T' he)

def Accurate (h : ℕ) (F : Scores) (α : ℝ) :=
  ∀ Y : MapX, Local k Y → NativeHybrid.error k (NativeCube.lowBits k h)
    (fun T z ↦ F (Y T z)) ≤ α

end

/-! ## Restricting the observer only at fixed public data -/

section

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open HelperEntropy
open NativeHints
open NativeAux

open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Mini.Remix (atRoot smaller)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "im" => HelperEntropy.Image k
local notation "offer" => ViewObserver k

open IntervalCover.Circuit.Gates.Decode (queryPoly)
open Extrapolate (score)
local notation "Scores" => HelperEntropy.Observation k → Bits (dimension k) → ℝ

open NativeShift (shifted shifted_gates shift_gap table pay_eq)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe_mark)
open NativeCube (Enough)
variable {u w a b : ℕ}
local notation "π₀" => (Fin u ⊕ Fin w) ≃ Fin (dimension k)
local notation "Move" => Bits (dimension k) → HelperEntropy.Observation k
local notation "ideal" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "Part" => Fin u → HelperEntropy.Image k

theorem Accurate.simulated {h : ℕ} {F : Scores} {α : ℝ} (hf : Accurate k h F α) :
    NativeHybrid.Simulated k h F α :=
  fun hk c x e t ↦ hf _ (local_sim k hk c x e t)

def Sections (π : π₀) (b : ℕ) (F : Scores) :=
  ∀ (X : (Fin u → im) → Obs) (y : Bits w),
    (∀ r, publicMask k (chosen π) (X r).1 = publicMask k (chosen π) (X 0).1) →
    (∀ r, (X r).2 = (X 0).2) →
    Responses b (fun r x ↦ F (X r) (put π y x))

theorem accurate {r : ℕ} (π : π₀) {F : Scores}
    (hf : ∀ (X : (Fin u → im) → Obs) (y : Bits w),
      (∀ v, publicMask k (chosen π) (X v).1 = publicMask k (chosen π) (X 0).1) →
      (∀ v, (X v).2 = (X 0).2) →
      Pass r k (fun v x ↦ F (X v) (put π y x))) :
    Accurate k r F ((1/2:ℝ)^k) := by
  intro Y hY
  apply compare π _ (NativeCube.representative k r)
  intro T z y
  let X := fun (U : Part) ↦ Y (T + insertRows π U) z
  have he (U : Part) := hY (chosen π) (T + insertRows π U) (T + insertRows π 0) z
    (fun i hi ↦ by rw [Pi.add_apply,Pi.add_apply,insert_outside π U i hi,insert_outside π 0 i hi])
  exact hf X y (fun v ↦ (he v).1) (fun v ↦ (he v).2)

theorem sections_bound (π : π₀) (ha : 0 < a)
    (hp : b+2^(2*a)*(2*NativeAux.bits k+k) ≤ a*u)
    {F : Scores} (hf : Sections k π b F) :
    Accurate k (2*a) F ((1/2:ℝ)^k) := by
  apply accurate k π
  intro X y hm hc f hv hb
  exact average_bound ha (image_covers k _) (NativeAux.image_card k)
    hp f hv hb (hf X y hm hc)

def Approximate (D : offer) (Z : Move) (δ : ℝ) :=
  ∀ s, |observe k D s s - score (translated k s (Z s)) D| ≤ δ

theorem real_bound (D : offer) (Z : Move) {δ : ℝ} (hz : Approximate k D Z δ) :
    NativeProtocol.realGap k D ≤ δ +
      NativeProtocol.gap k (fun s ↦ shifted k D (Z s)) (blank k) := by
  rw [NativeProtocol.realGap,Tangent.Clique.Direct.Complement.real_score,shift_gap]
  simp_rw [← observe_mark]
  have he : (𝔼 _ : Ks, score ideal D) = score ideal D :=
    Finset.expect_const Finset.univ_nonempty _
  conv_lhs => rhs; rhs; rw [← he]
  rw [← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans ?_
  conv_rhs => lhs; rw [← Finset.expect_const (s := (Finset.univ : Finset Ks))
    Finset.univ_nonempty δ]
  rw [← Finset.expect_add_distrib]
  exact Finset.expect_le_expect fun s _ ↦
    (abs_sub_le _ _ _).trans (add_le_add (hz s) le_rfl)

def Feasible (D : offer) (δ : ℝ) :=
  ∃ (u w : ℕ) (π : (Fin u ⊕ Fin w) ≃ Fin (dimension k)) (a b : ℕ) (Z : Move),
    0 < a ∧ Enough k (2*a) ∧ b+2^(2*a)*(2*NativeAux.bits k+k) ≤ a*u ∧
    Approximate k D Z δ ∧ Sections k π b (table k D Z)

def Ready (D : offer) (δ : ℝ) :=
  ∃ (r : ℕ) (Z : Move), Enough k r ∧ Approximate k D Z δ ∧
    Accurate k r (table k D Z) ((1/2:ℝ)^k)

theorem ready_secure (hl : Hard dimension) (P : Polynomial ℕ)
    (D : ∀ i, ViewObserver i) (hd : Small D P) (δ : ℕ → ℝ)
    (hδ : negligible (fun i ↦ ENNReal.ofReal (δ i)))
    (h : ∀ᶠ i in atTop, Ready i (D i) (δ i)) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) := by
  obtain ⟨ε,hε,ht⟩ := NativeHybrid.family_simulated hl (queryPoly P)
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add
    (negligible_ofReal_add hδ (negligible_ofReal_add hε DiscreteGaussianTail.half_pow_negligible))
    (NativeFlip.zero_to_ideal hl P D hd))
  filter_upwards [h,ht] with i hi hh
  obtain ⟨_,Z,hb,hz,hf⟩ := hi
  have hc := hf.simulated
  rw [← pay_eq] at hc
  apply ENNReal.ofReal_le_ofReal
  exact (NativeProtocol.original_gap i (D i)).trans (add_le_add
    ((real_bound i _ Z hz).trans (add_le_add le_rfl
      (hh _ hb _ (fun s ↦ shifted_gates i P _ (hd i) (Z s)) _ hc (blank i)))) le_rfl)

theorem secure (hl : Hard dimension) (P : Polynomial ℕ)
    (D : ∀ i, ViewObserver i) (hd : Small D P) (δ : ℕ → ℝ)
    (hδ : negligible (fun i ↦ ENNReal.ofReal (δ i)))
    (h : ∀ᶠ i in atTop, Feasible i (D i) (δ i)) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) := by
  apply ready_secure hl P D hd δ hδ
  filter_upwards [h] with i hi
  obtain ⟨u,w,π,a,b,Z,ha,hb,hp,hz,hf⟩ := hi
  exact ⟨_,Z,hb,hz,sections_bound i π ha hp hf⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeRows
