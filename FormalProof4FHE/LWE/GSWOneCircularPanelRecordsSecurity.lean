import FormalProof4FHE.LWE.GSWOneCircularPanelRecordsRank

/-! # Repeated avoidance tests of bounded rank -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PanelRecords
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open IntervalCover (noise)
open DigitSlice (Observers)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open FreeSet (aux)
open FreeSet (amount)
open UniformCharge (eval raw)
open PairMarkers (stored)
open UniformCharge (independent original)
open CleanTrials (depth)
open PairBalance (test)
open LocalReserve (average)
open SparseSigns (high)
open CleanTrials (gap restore)

/-! ## A stable family with any inverse polynomial average probability of success -/

section
variable (k : ℕ)
local notation "K" => (k+1)
local notation "m" => amount k
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "realView" => GSWOneCircular.real (native k) (dimension k) (publicSamples k) (noise k)
local notation "Obs" => HelperEntropy.Observation k
local notation "sets" => PositiveSet.sets k
local notation "Test" => HelperEntropy.Observation k → ℝ
local notation "Family" => ({A // A ∈ PositiveSet.sets k} → ViewObserver k)

def depth (b r : ℕ) := b + r * (b+2)

def Tests (E : Family) (b r : ℕ) (f : Test) :=
  ∃ F : offer, Mixture wire F (depth b r) ∧ Stable k E (eval k F) ∧ f = eval k F

theorem first {E : Family} {F : offer} {b : ℕ} (hf : Mixture wire F b)
    (hs : Stable k E (eval k F)) : Tests k E b 0 (eval k F) :=
  ⟨F,by simpa [depth] using hf,hs,rfl⟩

theorem always {E : Family} {F : offer} (b : ℕ)
    (hs : Stable k E (eval k F)) : Tests k E b 0 (fun _ ↦ 1) := by
  refine ⟨_,ShiftBounds.constant k true _,?_,?_⟩
  · intro A y
    exact (hs A y).imp_left fun h ↦ ⟨by simp [ShiftBounds.below,eval],h.2⟩
  funext x
  simp [ShiftBounds.below,eval]

theorem extend {E : Family} {b : ℕ} (hd : ∀ A, Mixture wire (E A) b) :
    CleanTrials.Extend (checkSet k E) (Tests k E b) := by
  rintro r f ⟨F,hf,hs,rfl⟩ A
  let H := NativeOrbit.jointly F (StablePairs.inverse k (E A))
  have hh (x : Obs) : eval k H x = eval k F x * (1 - checkSet k E A x) := by
    have ha : eval k H x = eval k F x * eval k (StablePairs.inverse k (E A)) x :=
      NativeOrbit.agree _ _ _
    rw [ha,StablePairs.reverse,checkSet]
  refine ⟨H,?_,?_,funext (fun x ↦ (hh x).symm)⟩
  · rw [show depth b (r+1) = depth b r + (b+1) + 1 by unfold depth; ring]
    exact NativeOrbit.jointly_size hf (NativeReserve.invert (hd A))
  intro T y
  exact (hs T y).imp_left fun h ↦ ⟨by rw [hh,hh,h.1,h.2],h.2⟩

theorem compare {b c t : ℕ} {δ : ℝ} (hu : PanelFamily.Bound k c δ)
    {E : Family} (hr : PanelFamily.Rank k E (K^m))
    (hd : ∀ A, Mixture wire (E A) b) (ht : depth b t ≤ c) :
    CleanTrials.Comparison (raw k) (checkSet k E) (Tests k E b) t δ := by
  rintro r h f ⟨F,hf,hs,rfl⟩
  have hj : depth b r + b + 1 ≤ c := by
    have h' : depth b (r+1) ≤ depth b t := Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _
    unfold depth at h' ht ⊢
    rw [Nat.succ_mul] at h'
    omega
  simp only [CleanTrials.rate,Finset.mul_expect]
  rw [CleanTrials.mix]
  refine (Finset.abs_expect_le _ _).trans ?_
  simp_rw [← weighted k hs]
  exact PanelFamily.low_rank k hu _
    (fun A ↦ TableMoment.grow (NativeOrbit.jointly_size hf (hd A)) hj) (product_rank k F hr)

noncomputable def rare (E : Family) (r : ℕ) :=
  𝔼 y, if 1 ≤ r * CleanTrials.rate (checkSet k E) y then (0:ℝ) else 1

theorem finite [Nonempty sets] {b c t r : ℕ} {δ : ℝ} (hu : PanelFamily.Bound k c δ)
    {E : Family} {F : offer} (hr : PanelFamily.Rank k E (K^m))
    (hd : ∀ A, Mixture wire (E A) b) (hf : Mixture wire F b)
    (hs : Stable k E (eval k F)) (ht : depth b t ≤ c)
    {d : ℝ} (hp : 0 < d) (hx : d * r ≤ t) :
    |score realView F - score fair F| ≤
      2 * (t * δ) + (1/d + rare k E r) := by
  have hv : CleanTrials.Valid (checkSet k E) :=
    fun _ _ ↦ ⟨ENNReal.toReal_nonneg,ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one⟩
  have he := restore (raw k) _ (extend k hd) (compare k hu hr hd ht) hv
    (always k b hs) (first k hf hs)
    (fun _ ↦ ⟨ENNReal.toReal_nonneg,ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one⟩)
  rw [gap,original,independent] at he
  refine he.trans (add_le_add le_rfl (CleanTrials.uniform _ hv t
    (fun y ↦ 1 ≤ r * CleanTrials.rate (checkSet k E) y) hp ?_))
  intro x h
  calc
    _ ≤ d * (r * CleanTrials.rate (checkSet k E) x) := le_mul_of_one_le_right hp.le h
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hx (CleanTrials.interval _ hv x).1

end

/-! ## From inverse polynomial avoidance to the stored game at every polynomial degree -/

section
variable (k : ℕ)
local notation "K" => (k+1)
local notation "m" => amount k
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "realView" => GSWOneCircular.real (native k) (dimension k) (publicSamples k) (noise k)
local notation "adv" => advantage (native k) (dimension k) (publicSamples k) (noise k)
local notation "sets" => PositiveSet.sets k
local notation "Family" => ({A // A ∈ PositiveSet.sets k} → ViewObserver k)

/-- With high probability on uniform inputs, the average of the
record tests is at least 1/r. Each test can scale the original decision
without increasing the matrix rank of the family. -/
def Certified (b r : ℕ) (ρ : ℝ) (F : offer) :=
  ∃ (E : Family), (∀ A, Mixture wire (E A) b) ∧ PanelFamily.Rank k E (K^m) ∧
    Stable k E (eval k F) ∧ rare k E r ≤ ρ

noncomputable def trials (R : Polynomial ℕ) (a : ℕ) := (Polynomial.X+1)^(a+1)*R

noncomputable def cost (P R : Polynomial ℕ) (a : ℕ) := P + trials R a * (P+2)

theorem priced {a : ℕ} (P R : Polynomial ℕ) (F : offer) (hf : Mixture wire F (P.eval k))
    {ρ : ℝ} (h : Certified k (P.eval k) (R.eval k) ρ F) (hk : FreeSet.Ready k)
    {δ : ℝ} (hu : PanelFamily.Bound k ((cost P R a).eval k) δ) :
    (adv) F ≤ 1/(k+1:ℝ)^(a+1) +
      (↑((2*trials R a).eval k)*max δ 0 + max ρ 0 + IntervalTriangle.baseline k F) := by
  let Q := GSWOneCircular.zero (native k) (dimension k) (publicSamples k) (noise k)
  change |score realView F - score Q F| ≤ _
  have : Nonempty sets := IntervalOrder.nonempty k (PositiveSet.plenty k hk)
  obtain ⟨E,hd,hr,hs,he⟩ := h
  have ht : depth (P.eval k) ((trials R a).eval k) ≤ (cost P R a).eval k := by
    simp [depth,cost]
  have hx : (k+1:ℝ)^(a+1) * ↑(R.eval k) ≤ ↑((trials R a).eval k) := by
    simp [trials]
  have hh := finite k hu hr hd hf hs ht (by positivity) hx
  have hp := (abs_sub_le _ (score fair F) (score Q F)).trans
    (add_le_add hh (abs_sub_comm _ _).le)
  have hδ := mul_le_mul_of_nonneg_left (le_max_left δ 0)
    (by positivity : (0:ℝ) ≤ 2 * ↑((trials R a).eval k))
  simp only [Polynomial.eval_mul,Polynomial.eval_ofNat,Nat.cast_mul,Nat.cast_ofNat]
  unfold IntervalTriangle.baseline
  dsimp only [Q] at hp ⊢
  linarith only [hp,hδ,he.trans (le_max_left _ 0)]

end

theorem secure (hl : OuterLWE.Secure FreeSet.index aux) (P R : Polynomial ℕ)
    (F : Observers) (hf : Small F P) {ρ : ℕ → ℝ}
    (hr : negligible (fun i ↦ ENNReal.ofReal (ρ i)))
    (h : ∀ᶠ i in atTop, Certified i (P.eval i) (R.eval i) (ρ i) (F i)) :
    DigitSlice.Secure noise F := by
  choose δ hd hu using fun a ↦ PanelFamily.uniform hl (cost P R a)
  have hn (a : ℕ) := negligible_ofReal_add
    (negligible_ofReal_add
      (scaled (2 * trials R a) (f := fun i ↦ max (δ a i) 0) (by simpa using hd a))
      (show negligible (fun i ↦ ENNReal.ofReal (max (ρ i) 0)) by simpa using hr))
    (IntervalTriangle.zero_private hl P F hf)
  refine UniformCharge.criterion (fun _ ↦ abs_nonneg _) _ ?_ hn ?_
  · intro a i
    unfold IntervalTriangle.baseline
    positivity
  intro a
  filter_upwards [h,FreeSet.ready,hu a] with i hi hk he
  exact priced i P R (F i) (hf i) hi hk he

end FormalProof4FHE.LWE.GSWOneCircular.PanelRecords
