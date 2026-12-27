import FormalProof4FHE.LWE.GSWOneCircularOrdinaryRankSecurity

/-! # Approximating the ordinary zero test with interactive protocols and public coins -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.OrdinaryMix
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open HelperEntropy (resample force resample_square)
open OrdinaryTest (selected entered free bias test)
open ZeroResponse (mask)
open SimultaneousKeys (seeds)
open SameResponse (negate)
open OppositePlant (plant)
open NativeSpan (mass applyRow matrix_kernel)
open PlantedMasks (delta pulse pulse_mean total_energy)
open OrdinaryRank (change response representation budget)
open NativeProtocol (Approx)

/-! ## Averaging the ordinary zero test before imposing any rank restriction -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Mask" => PlantedMasks.Mask k
local notation "Half" => (1/2:ℝ)^k

local notation "Bound" => OppositePlant.Room k
local notation "Cap" => OppositePlant.allowance k
local notation "flip" => negate (dimension k)
local notation "classOf" => SameResponse.tag (ZeroResponse.first k)
local notation "Table" => Bits (dimension k) → PlantedMasks.Mask k → ℝ
local notation "Rows" => Fin (dimension k) → HelperEntropy.Image k
local notation "rankCap" => 2^OrdinaryRank.budget k
local notation "Draw" => Bits (dimension k) → Bits (dimension k) →
  HelperEntropy.Projection k → HelperEntropy.Projection k
local notation "cost" => Fintype.card (Fin (dimension k) × Bool)
local notation "unforced" => fun (_ _ : Bits (dimension k)) (C : HelperEntropy.Projection k) ↦ C

variable {I : Type} [Fintype I]

noncomputable def combine (p : I → ℝ) (B : I → Table) : Table :=
  fun t A ↦ ∑ i, p i * B i t A

theorem score_mix (p : I → ℝ) (B : I → Table) :
    bias k (combine k p B) = ∑ i, p i * bias k (B i) := by
  have he (s t : Ks) (C : Rows) : response k (combine k p B) s t C =
      ∑ i, p i * response k (B i) s t C := by
    simp only [response,expectation,combine,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _
  simp only [representation,resample,change,delta,he,Finset.expect_sum_comm,
    ← Finset.mul_expect,← mul_sub,← Finset.sum_sub_distrib]

theorem bias_mix (hb : Bound) (hc : cost * rankCap ≤ 2^Cap)
    (p : I → ℝ) (B : I → Table) (hp : ∀ i, 0 ≤ p i) (ht : (∑ i, p i) = 1)
    (hr : ∀ i, (Matrix.of (B i)).rank ≤ rankCap) (hu : ∀ i x y, |B i x y| ≤ 1) :
    |bias k (combine k p B)| ≤ Half := by
  rw [score_mix]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hx : Half = ∑ i, p i * Half := by rw [← Finset.sum_mul,ht,one_mul]
  conv_rhs => rw [hx]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [abs_mul,abs_of_nonneg (hp i)]
  exact mul_le_mul_of_nonneg_left (OrdinaryRank.small k hb hc _ (hu i)
    (fun s ↦ (OrdinaryRank.at_le k _ s).trans (hr i))) (hp i)

noncomputable def run (f : Draw) (T : Table) :=
  resample classOf (fun s y ↦ 𝔼 C, expectation (seeds k)
    (fun x ↦ T (flip y) (mask k (f s (flip y) C) x + selected k s)))

theorem formula (T : Table) : bias k T = run k (plant k) T - run k unforced T := rfl

theorem mono (f : Draw) {V T : Table} (h : ∀ t A, V t A ≤ T t A) : run k f V ≤ run k f T := by
  exact HelperEntropy.resample_le fun _ _ _ ↦ Finset.expect_le_expect fun _ _ ↦
    Span.mono_E _ fun _ ↦ h _ _

theorem run_error (f : Draw) {V T : Table} {η : ℝ}
    (h : ∀ t A, |V t A - T t A| ≤ η) : |run k f V - run k f T| ≤ η := by
  refine (FiberPlant.abs_gap _ _ _).trans (le_trans
    (HelperEntropy.resample_le (h := fun _ _ ↦ η) fun s y _ ↦ ?_)
      (HelperEntropy.resample_const _ _).le)
  rw [← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun C _ ↦ ?_)
  exact (NativeAux.abs_average _ _ _).trans
    ((Span.mono_E _ fun _ ↦ h _ _).trans_eq (expectation_const _ _))

end

/-! ## Approximation and one-sided bounds tested on independent projections -/

section

variable (k : ℕ)
local notation "Mask" => PlantedMasks.Mask k
local notation "Half" => (1/2:ℝ)^k

local notation "Bound" => OppositePlant.Room k
local notation "Cap" => OppositePlant.allowance k
local notation "Table" => Bits (dimension k) → PlantedMasks.Mask k → ℝ
local notation "rankCap" => 2^OrdinaryRank.budget k
local notation "Draw" => Bits (dimension k) → Bits (dimension k) →
  HelperEntropy.Projection k → HelperEntropy.Projection k
local notation "cost" => Fintype.card (Fin (dimension k) × Bool)
local notation "unforced" => fun (_ _ : Bits (dimension k)) (C : HelperEntropy.Projection k) ↦ C

theorem approximate (hb : Bound) (hc : cost * rankCap ≤ 2^Cap)
    {T : Table} {η : ℝ} (h : Approx T rankCap η) :
    |bias k T| ≤ Half + (η + η) := by
  obtain ⟨I,hI,p,B,hp,ht,hr,hu,he⟩ := h
  have hx : ∀ t A, |T t A - combine k p B t A| ≤ η := he
  refine le_trans (b := |bias k (combine k p B)| + (η+η)) ?_
    (add_le_add (bias_mix k hb hc p B hp ht hr hu) le_rfl)
  rw [← sub_le_iff_le_add']
  refine (abs_sub_abs_le_abs_sub _ _).trans ?_
  rw [formula,formula,sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add (run_error k _ hx) (run_error k _ hx))

def Sandwich (T : Table) (ε : ℝ) : Prop :=
  ∃ L U : Table, Approx L rankCap 0 ∧ Approx U rankCap 0 ∧
    (∀ t A, L t A ≤ T t A ∧ T t A ≤ U t A) ∧
    run k unforced U - run k unforced L ≤ ε

theorem squeeze (hb : Bound) (hc : cost * rankCap ≤ 2^Cap)
    {T : Table} {ε : ℝ} (h : Sandwich k T ε) : |bias k T| ≤ Half + ε := by
  obtain ⟨L,U,hl,hu,hh,he⟩ := h
  have ha (f : Draw) := mono k f (V := L) (T := T) (fun t A ↦ (hh t A).1)
  have hz (f : Draw) := mono k f (V := T) (T := U) (fun t A ↦ (hh t A).2)
  have hl' := (abs_le.mp (approximate k hb hc hl)).1
  have hu' := (abs_le.mp (approximate k hb hc hu)).2
  rw [formula] at hl' hu' ⊢
  exact abs_le.mpr ⟨by linarith only [ha (plant k),hz unforced,hl',he],
    by linarith only [hz (plant k),ha unforced,hu',he]⟩

end

/-! ## Security with public coins or occasional overflow on the independent experiment -/

section

local notation "Adv" => fun (i : ℕ) (D : ViewObserver i) ↦
  advantage (native i) (dimension i) (publicSamples i) (fresh i) D

variable (hl : Hard dimension) (P : Polynomial ℕ) (D : ∀ i, ViewObserver i)
    (hD : Small D P) (η : ℕ → ℝ) (hη : negligible (fun i ↦ ENNReal.ofReal (η i)))

include hl hD hη

theorem original
    (hr : ∀ᶠ i in atTop, Approx (test i (D i)) (2^OrdinaryRank.budget i) (η i)) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  refine OrdinaryTest.of_bound hl P D hD (negligible_of_eventuallyLE ?_
    (negligible_ofReal_add DiscreteGaussianTail.half_pow_negligible (negligible_ofReal_add hη hη)))
  filter_upwards [OppositePlant.room,OrdinaryRank.size,hr] with i hb hc hi
  exact ENNReal.ofReal_le_ofReal (approximate i hb hc hi)

theorem sandwich
    (hr : ∀ᶠ i in atTop, Sandwich i (test i (D i)) (η i)) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  refine OrdinaryTest.of_bound hl P D hD (negligible_of_eventuallyLE ?_
    (negligible_ofReal_add DiscreteGaussianTail.half_pow_negligible hη))
  filter_upwards [OppositePlant.room,OrdinaryRank.size,hr] with i hb hc hi
  exact ENNReal.ofReal_le_ofReal (squeeze i hb hc hi)

theorem protocols
    (hr : ∀ᶠ i in atTop, ∃ (I : Type) (_ : Fintype I) (p : I → ℝ)
        (B : I → Bits (dimension i) → PlantedMasks.Mask i → ℝ),
      (∀ j, 0 ≤ p j) ∧ (∑ j, p j) = 1 ∧
      (∀ j, ∃ l ≤ 2^OrdinaryRank.budget i, Mask.Protocol l (B j)) ∧
      (∀ j t A, |B j t A| ≤ 1) ∧
      ∀ t A, |test i (D i) t A - ∑ j, p j * B j t A| ≤ η i) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  apply original hl P D hD η hη
  filter_upwards [hr] with i hi
  obtain ⟨I,hI,p,B,hp,ht,hc,hu,he⟩ := hi
  exact NativeProtocol.protocol_approx p B hp ht hc hu he

end

end FormalProof4FHE.LWE.GSWOneCircular.OrdinaryMix
