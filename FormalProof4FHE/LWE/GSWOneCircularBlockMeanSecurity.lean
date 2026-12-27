import FormalProof4FHE.LWE.GSWOneCircularBlockMeanAverages

/-! # Simultaneous bounds for overlapping blocks on the complete key -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.BlockMean
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

open StoredParity.Circuit.Correction
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open NativeBias (iid_average uniform_average)
open NativeShort (price project mat)
open HelperEntropy (exchange)
open NativeExtend (medium)
open NativeSpread (fixed uniform start risk branch output simulate shifted embed SmallCost)
open NativeResize (widen merge discrepancy)
open TFHE.NoiseBounds
open HelperEntropy (padding modulus_split high)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix
  (atRoot smaller square_bound poly_mono index_negligible)
open Tangent.Clique.Direct.Flip.Original (size size_eq)

open IntervalDepth (idx below keep budget budget_le split_modulus)
open IntervalCover (radiusAt)
open NativeLift (work cap cap_small mean_charge)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open IntervalCover (noise)
open Restriction (join masks Masks joined)
open IntervalLift (first second toll fee)
open LocalInterval (Partition block expand AffineOn Priced)
open ParityGrid (Place Layout encode model turn belongs)
open NativeParity (offset)
open IntervalDepth (observe)
open NativeHints (address address_pair address_body address_public)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow)
open IntervalBits (high low band)
open LocalLevels (Active Internal Affected delta proxy change gap Paid Valid)
open IntervalBits (mass frame bitAt)
open DigitSlice (coefficient bill)
open WindowMask (SmallMean)

open ResponseBasis (Pair reference vector firstLevel)
open LocalLevels (phases)

/-! ## Uniform control of every nonempty list of block averages -/

section

variable (k : ℕ)
local notation "Y" => Correction.Affine.Body k
local notation "O" => ViewObserver k
local notation "adv" => advantage (native k) (dimension k) (publicSamples k) (IntervalCover.noise k)

variable {j : ℕ} (a : ℕ)
local notation "Part" => LocalInterval.Partition k j

def SmallMeans (F : Y → ℝ) (ε : ℝ) (i : ℕ) : Prop :=
  ∀ (e : Partition k i) (v : Y), |average k (block k e) a F v| ≤ ε

noncomputable def many (F : Y → ℝ) : List Part → Y → ℝ
  | [] => F
  | e :: L => average k (block k e) a (many F L)

theorem many_small (F : Y → ℝ) {ε : ℝ} (h : SmallMeans k a F ε j)
    (L : List Part) (hl : L ≠ []) (v : Y) :
    |many k a F L v| ≤ ε := by
  induction L generalizing v with
  | nil => exact (hl rfl).elim
  | cons e L ih =>
    by_cases he : L = []
    · rw [he,many,many]
      exact h e v
    rw [many]
    exact (Finset.abs_expect_le _ _).trans
      (Finset.expect_le Finset.univ_nonempty fun _ _ ↦ ih he _)

noncomputable def residual (F : Y → ℝ) : List Part → Y → ℝ
  | [] => F
  | e :: L => residual F L - average k (block k e) a (residual F L)

theorem difference (F : Y → ℝ) {ε : ℝ} (h : SmallMeans k a F ε j)
    (L : List Part) (v : Y) :
    |F v - residual k a F L v| ≤ ((2:ℝ)^L.length - 1)*ε := by
  induction L generalizing v with
  | nil => simp [residual]
  | cons e L ih =>
    let H := block k e
    let G := residual k a F L
    let b := ((2:ℝ)^L.length - 1)*ε
    have hd : |average k H a F v - average k H a G v| ≤ b := by
      unfold average
      rw [← Finset.expect_sub_distrib]
      exact (Finset.abs_expect_le _ _).trans
        (Finset.expect_le Finset.univ_nonempty fun _ _ ↦ ih _)
    have hb : |average k H a G v| ≤ b + ε :=
      (sub_le_iff_le_add.mp (abs_sub_abs_le_abs_sub _ (average k H a F v))).trans
        (add_le_add (by rwa [abs_sub_comm]) (h e v))
    rw [residual,Pi.sub_apply,← sub_add,List.length_cons,pow_succ]
    refine (abs_add_le _ _).trans ((add_le_add (ih v) hb).trans_eq ?_)
    unfold b
    ring

theorem residual_bound (D : O) {ε : ℝ} (h : SmallMeans k a (profile k D) ε j)
    (L : List Part) :
    |adv D - abs (residual k a (profile k D) L 0)| ≤ ((2:ℝ)^L.length - 1)*ε := by
  rw [original]
  exact (abs_abs_sub_abs_le _ _).trans (difference k a _ h L 0)

end

/-! ## Every nonempty batch of shifts has one common error -/

section

def Uniform (j a : ℕ → ℕ) :=
  ∀ P : Polynomial ℕ, ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
    ∀ᶠ i in atTop, 0 ≤ ε i ∧ ∀ D : ViewObserver i,
      Mixture (StoredParity.Circuit.wires i) D (P.eval i) →
        SmallMeans i (a i) (profile i D) (ε i) (j i)

theorem uniform {j a : ℕ → ℕ} (h : Paid j a) : Uniform j a := by
  intro P
  obtain ⟨δ,hδ,hp⟩ := h P
  let ε (i : ℕ) := IntervalBits.loss i (band i) + δ i
  have he : negligible (fun i ↦ ENNReal.ofReal (ε i)) :=
    negligible_ofReal_add IntervalBits.loss_small hδ
  refine ⟨fun i ↦ max (ε i) 0,negligible_of_le ?_ he,?_⟩
  · intro i
    simp
  filter_upwards [hp,LocalLevels.active_bound,eventually_ge_atTop 2] with i hi hb hk
  exact ⟨le_max_right _ _,fun D hd e v ↦
    (finite i e hk hb hi D hd v).trans (le_max_left _ _)⟩

theorem simultaneous {j a : ℕ → ℕ} (h : Uniform j a) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ D : ViewObserver i, Mixture (StoredParity.Circuit.wires i) D (P.eval i) →
        ∀ L : List (Partition i (j i)), L ≠ [] →
        ∀ v : Correction.Affine.Body i, |many i (a i) (profile i D) L v| ≤ ε i := by
  obtain ⟨ε,hε,hp⟩ := h P
  refine ⟨ε,hε,?_⟩
  filter_upwards [hp] with i hi
  exact fun D hd ↦ many_small i _ _ (hi.2 D hd)

theorem combined (hl : Hard dimension) :
    Operational.Reusable IntervalCover.noise ∧ Operational.Through IntervalCover.noise 14 ∧
    ∃ j a : ℕ → ℕ, Monotone a ∧ Tendsto a atTop atTop ∧ Valid j a ∧ Uniform j a := by
  obtain ⟨hc,hg⟩ := Operational.interval_family hl
  obtain ⟨j,a,hm,ht,h⟩ := LocalLevels.growing hl
  exact ⟨hc,hg,j,a,hm,ht,h,uniform h.paid⟩

end

/-! ## A product of differences for every logarithmic list -/

section

local notation "Adv" k:arg d:arg =>
  advantage (native k) (dimension k) (publicSamples k) (IntervalCover.noise k) d

theorem compare {j a : ℕ → ℕ} (h : Uniform j a) (P Q : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ D : ViewObserver i, Mixture (StoredParity.Circuit.wires i) D (P.eval i) →
        ∀ L : List (Partition i (j i)), 2^L.length ≤ Q.eval i →
          |Adv i D - abs (residual i (a i) (profile i D) L 0)| ≤ ε i := by
  obtain ⟨ε,hε,hp⟩ := h P
  refine ⟨_,scaled Q hε,?_⟩
  filter_upwards [hp] with i hi
  intro D hd L hl
  refine (residual_bound i _ D (hi.2 D hd) L).trans (mul_le_mul_of_nonneg_right ?_ hi.1)
  exact (sub_le_self _ zero_le_one).trans (by exact_mod_cast hl)

theorem complete_iff {j a : ℕ → ℕ} (h : Uniform j a)
    (L : ∀ i, List (Partition i (j i))) (Q : Polynomial ℕ)
    (hl : ∀ᶠ i in atTop, 2^(L i).length ≤ Q.eval i) :
    (∀ d, Operational.Through IntervalCover.noise d) ↔
    ∀ (P : Polynomial ℕ) (D : ∀ i, ViewObserver i), Small D P →
      negligible (fun i ↦ ENNReal.ofReal |residual i (a i) (profile i (D i)) (L i) 0|) := by
  constructor
  · intro hu P D hd
    obtain ⟨ε,hε,ht⟩ := compare h P Q
    refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add
      (show negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) from
        hu P.natDegree P D le_rfl hd) hε)
    filter_upwards [ht,hl] with i hi hb
    apply ENNReal.ofReal_le_ofReal
    linarith [(abs_le.mp (hi _ (hd i) _ hb)).1]
  intro hu d P D _ hd
  obtain ⟨ε,hε,ht⟩ := compare h P Q
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add (hu P D hd) hε)
  filter_upwards [ht,hl] with i hi hb
  apply ENNReal.ofReal_le_ofReal
  linarith [(abs_le.mp (hi _ (hd i) _ hb)).2]

end

end FormalProof4FHE.LWE.GSWOneCircular.BlockMean
