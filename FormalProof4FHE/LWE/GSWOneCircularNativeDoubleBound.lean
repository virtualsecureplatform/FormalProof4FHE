import FormalProof4FHE.LWE.GSWOneCircularNativeDoubleInteraction

/-! # Security from the entropy in both binary strings -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeDouble
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow observe blank)
open Extrapolate (score)

open NativePad (base depth length Sample Test Fits Efficient markBatch masked hint input encode
  slice offset test trial transform error convert given missing rate overhead)
open Mini.Remix (atRoot smaller square_bound poly_mono index_negligible)
open HelperEntropy (padding modulus_split)
open NativeBias (uniform_average iid_average)

/-! ## A rank budget for the auxiliary binary string -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "D" => base k
local notation "m" => length k
local notation "Kp" => Bits (length k)
local notation "Vec" => Fin (dimension k) → ZMod (base k)
local notation "Cmat" => Fin (length k) → Fin (dimension k) → ZMod (base k)
local notation "Scores" => HelperEntropy.Observation k → Bits (dimension k) → ℝ

open LeftoverHash (binarySubsetSum)
open NativeProtocol (pull_rank Robust)
local notation "Responses" => HelperEntropy.Observation k → Bits (length k) →
  (Fin (length k) → Fin (dimension k) → ZMod (base k)) →
    (Fin (dimension k) → ZMod (base k)) → ℝ
local notation "Mat" => ((Cmat) × (Vec)) → Bits (length k) → ℝ
local notation "Half" => (1/2:ℝ)^k

def room := 2^(m - ((2*scale k)*N + 2*k))

theorem room_le (hk : 4 ≤ k) :
    (room k:ℝ) * Fintype.card (Vec) / 2^m ≤ Half^2 := by
  have hl : room k * 2^((2*scale k)*N + 2*k) ≤ 2^m := by
    rw [room,← pow_add,Nat.sub_add_cancel (NativePad.capacity k hk)]
  have hc : Fintype.card (Vec) = 2^((2*scale k)*N) := by
    have cv (n d : ℕ) [NeZero d] : Fintype.card (Fin n → ZMod d) = d^n := by
      rw [Fintype.card_fun,Fintype.card_fin,ZMod.card]
    exact (cv N D).trans (pow_mul 2 (2*scale k) N).symm
  rw [hc,div_pow,div_pow,one_pow,one_pow,← pow_mul,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  rw [pow_add,mul_comm 2 k,← mul_assoc] at hl
  exact_mod_cast hl

def sectionAt (A : Responses) (X : Obs) : Mat := fun p t ↦ A X t p.1 p.2

noncomputable def extract (A : Responses) : Scores :=
  fun X s ↦ (𝔼 t, 𝔼 C, A X t C (hint k C t s)) - 𝔼 t, 𝔼 C, 𝔼 h, A X t C h

theorem extract_response (F : Test k) : extract k (response k F) = centered k F := rfl

theorem extract_sub (A B : Responses) : extract k (A-B) = extract k A - extract k B := by
  funext X s
  simp only [extract,Pi.sub_apply,Finset.expect_sub_distrib]
  ring

/-- This condition concerns only the variation of the marked batch as
the auxiliary binary string varies. All other words can be fixed first. -/
def Short (A : Responses) :=
  (∀ X, (Matrix.of (sectionAt k A X)).rank ≤ room k) ∧
    ∀ X t C h, |A X t C h| ≤ 1

theorem extracted (hk : 4 ≤ k) (A : Responses) (ha : Short k A) (X : Obs) (s : Ks) :
    |extract k A X s| ≤ Half := by
  let J := fun (t : Kp) (C : Cmat) (y : Vec) ↦ A X t C (y + binaryEmbed s)
  let perm := fun p : ((Cmat) × (Vec)) ↦ (p.1,p.2 + binaryEmbed s)
  have hr : NativeSpan.tableRank J ≤ room k :=
    (pull_rank (sectionAt k A X) perm id).trans (ha.1 X)
  have hu := NativeHybrid.ranked J hr (fun t C y ↦ ha.2 X t C _)
  have hv (t : Kp) (C : Cmat) : (𝔼 y, A X t C y) = 𝔼 y, J t C y :=
    (Fintype.expect_equiv (Equiv.addRight (binaryEmbed s : Vec))
      (J t C) (A X t C) (fun _ ↦ rfl)).symm
  unfold extract
  simp_rw [hv]
  rw [← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans ?_
  exact le_of_sq_le_sq (hu.trans (room_le k hk)) (by positivity : 0 ≤ Half)

end

/-! ## Combining the two sources of entropy -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Obs" => HelperEntropy.Observation k
local notation "scaleOK" => (atRoot k ≤ k)
local notation "Wide" => ((k+1)^5 ≤ HelperEntropy.remaining k)
local notation "Budget" => NativeHints.budget k

open NativeProtocol (pull_rank Robust Approx)
open NativeBias (simulate dither)
local notation "Responses" => HelperEntropy.Observation k → Bits (length k) →
  (Fin (length k) → Fin (dimension k) → ZMod (base k)) →
    (Fin (dimension k) → ZMod (base k)) → ℝ
local notation "Half" => (1/2:ℝ)^k
local notation "toll" => NativeHints.loss k

/-- The first part is controlled by the entropy in t, the remainder by
that in s. Only the original test is subject to a circuit size bound. -/
def Splits (F : Test k) (η : ℝ) :=
  ∃ A : Responses, Short k A ∧ Robust (centered k F - extract k A) Budget η

noncomputable def bound (i : ℕ) (η : ℝ) :=
  let δ := NativeHints.loss i
  let ε := (1/2:ℝ)^i
  (δ + δ + (η + η + δ)) + (ε + ε)

theorem bound_small (η : ℕ → ℝ) (hη : negligible (fun i ↦ ENNReal.ofReal (η i))) :
    negligible (fun i ↦ ENNReal.ofReal (bound i (η i))) :=
  negligible_ofReal_add (negligible_ofReal_add
    (negligible_ofReal_add NativeHints.loss_small NativeHints.loss_small)
    (negligible_ofReal_add (negligible_ofReal_add hη hη) NativeHints.loss_small))
    (negligible_ofReal_add DiscreteGaussianTail.half_pow_negligible
      DiscreteGaussianTail.half_pow_negligible)

theorem split_cost (hk' : 4 ≤ k) (hs : Wide)
    (F : Test k) {η : ℝ} (h : Splits k F η)
    (Y : (Fin N → HelperEntropy.Image k) → HelperEntropy.Image k → Obs) :
    NativeHybrid.error k dither (fun T z ↦ centered k F (Y T z)) ≤ bound k η := by
  obtain ⟨A,ha,he⟩ := h
  let A' := fun T z ↦ extract k A (Y T z)
  let B := fun T z ↦ centered k F (Y T z)
  have hb : NativeHybrid.error k dither (B-A') ≤ toll + toll + (η+η+toll) :=
    NativeHybrid.robust_cost k hs dither Y (centered k F - extract k A) he
  have ha' : NativeHybrid.error k dither A' ≤ Half + Half :=
    NativeHybrid.approx_bound k dither A' (fun T z s ↦ extracted k hk' A ha (Y T z) s)
  exact (NativeHybrid.difference_bound k dither B A').trans (add_le_add hb ha')

theorem split_bound (hk : scaleOK) (hk' : 4 ≤ k) (hs : Wide)
    (F : Test k) {η : ℝ} (h : Splits k F η) :
    |interaction k F| ≤ bound k η := by
  rw [interaction,dite_eq_left hk,discrepancy,← Finset.expect_sub_distrib]
  exact (Finset.abs_expect_le _ _).trans (control k hk (centered k F) (fun c x e ↦
    split_cost k hk' hs F h (fun T z ↦ simulate k hk c x T e z)))

theorem split_secure (hl : Hard dimension) (P : Polynomial ℕ) (F : ∀ i, Test i)
    (hf : Efficient F P) (η : ℕ → ℝ) (hη : negligible (fun i ↦ ENNReal.ofReal (η i)))
    (h : ∀ᶠ i in atTop, Splits i (F i) (η i)) :
    negligible (fun i ↦ ENNReal.ofReal
      |score (sample i id) (F i) - score ($ᵗ (NativePad.Sample i)) (F i)|) := by
  apply (raw_iff hl P F hf).mpr
  refine negligible_of_eventuallyLE ?_ (bound_small η hη)
  filter_upwards [smaller,eventually_ge_atTop 4,HelperEntropy.space,h] with i hi hk hs ha
  exact ENNReal.ofReal_le_ofReal (split_bound i hi hk hs _ ha)

theorem stored_secure (hl : Hard dimension) (P : Polynomial ℕ)
    (d : ∀ i, ViewObserver i) (hd : Small d P) (η : ℕ → ℝ)
    (hη : negligible (fun i ↦ ENNReal.ofReal (η i)))
    (h : ∀ᶠ i in atTop, Splits i (test i (d i)) (η i)) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (d i))) := by
  have ht := split_secure hl _ _ (NativePad.test_efficient P d hd) η hη h
  have hu := (stored_iff hl P d hd).mpr
    ((raw_iff hl _ _ (NativePad.test_efficient P d hd)).mp ht)
  have hb := NativePad.ordinary hl _ _ (NativePad.test_efficient P d hd)
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add
    (negligible_ofReal_add NativePad.rate_small NativePad.rate_small)
    (negligible_ofReal_add hu hb))
  filter_upwards [eventually_ge_atTop 4] with i hi
  apply ENNReal.ofReal_le_ofReal
  have hm := NativePad.distance i hi (d i)
  rw [abs_sub_comm] at hm
  refine (sub_le_iff_le_add.mp (abs_le.mp hm).2).trans (add_le_add le_rfl ?_)
  rw [NativePad.gap]
  exact (abs_sub_le _ _ _).trans (add_le_add le_rfl (abs_sub_comm _ _).le)

theorem zero_rank {A B : Type} [Fintype B] (q₀ : ℕ) :
    (Matrix.of (0 : A → B → ℝ)).rank ≤ q₀ := by
  change (0 : Matrix A B ℝ).rank ≤ q₀
  rw [Matrix.rank_zero]
  exact Nat.zero_le _

theorem splits_short (F : Test k) (h : Short k (response k F)) : Splits k F 0 := by
  refine ⟨response k F,h,0,?_,?_⟩
  · exact NativeProtocol.rank_approx (zero_rank _) (by simp)
  simp [extract_response]

theorem splits_approx (F : Test k) {η : ℝ} (h : Approx (centered k F) Budget η) :
    Splits k F η := by
  refine ⟨0,⟨?_,?_⟩,centered k F,h,?_⟩
  · intro X
    have hz : sectionAt k 0 X = 0 := rfl
    rw [hz]
    exact zero_rank _
  · simp
  intro X
  simp [extract]

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeDouble
