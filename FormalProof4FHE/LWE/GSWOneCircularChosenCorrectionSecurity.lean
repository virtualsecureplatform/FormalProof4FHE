import FormalProof4FHE.LWE.GSWOneCircularChosenCorrectionSelection

/-! # The remaining score comparison with a secret-dependent choice -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ChosenCorrection
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open Mini.Remix (atRoot smaller)
open NativeTriangle (DimFamily)
open Recycle (encode)

open VectorOnly (useRange)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open RepeatedTests (both accept_both joint)
open Sketch (accept)

/-! ## Concentration of the score comparison with the full quadratic phase -/

section

variable (u : AnchoredHint.Range)
local notation "m" => useRange u
local notation "keys" i:arg => Bits (DimFamily.len (useRange u) i)
local notation "tr" i:arg => NativeTriangle.Table (useRange u) i
local notation "wire" i:arg => NativeTriangle.signals (useRange u) i
local notation "low" i:arg s:arg r:arg => Associated.build (useRange u) i s false r
local notation "adv" i:arg D:arg => advantage (native i) (dimension i) (publicSamples i) (fresh i) D
local notation "eta" i:arg => NativeTriangle.cost (useRange u) i
local notation "rho" i:arg => StoredParity.Circuit.Correction.Worst.loss i

local notation "coin" i:arg => Associated.Coins (useRange u) i
local notation "baseErr" i:arg D:arg s:arg Z:arg =>
  PhaseLink.discrepancy (useRange u) i D s (TableShift.phase s Z)
local notation "genuine" i:arg D:arg s:arg =>
  PhaseLink.center (useRange u) i D s
    (Triangle.signal (q := modulus (atRoot i)) (width (atRoot i) - 2*scale i) s)
local notation "synthetic" i:arg D:arg s:arg Z:arg =>
  PhaseLink.center (useRange u) i D s (TableShift.phase s Z)

local notation "offer" i:arg => ViewObserver i
local notation "family" i:arg => (keys i) → (coin i) → (tr i)

noncomputable def gap (i : ℕ) (D : offer i) (V : family i) (s : keys i) (r : coin i) :=
  |genuine i D s - synthetic i D s (V s r)|

noncomputable def distance (i : ℕ) (D : offer i) (V : family i) :=
  𝔼 s, 𝔼 r, |adv i D - gap u i D V s r|

noncomputable def residual (i : ℕ) (D : offer i) (V : family i) :=
  𝔼 s, 𝔼 r, baseErr i D s (V s r)

theorem bound (i : ℕ) (hk : atRoot i ≤ i) (he : narrowPrecision (atRoot i) ≤ 2^(atRoot i))
    (D : offer i) (V : family i) :
    distance u i D V ≤ TableSeed.error i D + (eta i + (eta i + rho i)) + residual u i D V := by
  have step (s : keys i) (r : coin i) :
      |adv i D - gap u i D V s r| ≤
        TableSeed.error i D + (eta i + (eta i + rho i)) + baseErr i D s (V s r) := by
    rw [add_assoc (TableSeed.error i D)]
    refine (abs_sub_le _ _ _).trans (add_le_add (MaskLift.endpoints i D) ?_)
    rw [abs_sub_comm,gap]
    refine (abs_abs_sub_abs_le _ _).trans ?_
    rw [MaskLift.target,sub_sub_sub_comm]
    exact (abs_sub _ _).trans (add_le_add (actual m i hk he D s) le_rfl)
  have hx := Finset.expect_le_expect (s := Finset.univ) fun s _ ↦
    Finset.expect_le_expect (s := Finset.univ) fun r _ ↦ step s r
  simp only [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty] at hx
  exact hx

def Available (B J : Polynomial ℕ) (i : ℕ) (V : family i) :=
  ∃ (L : Type) (_ : Fintype L) (_ : Nonempty L), Fintype.card L ≤ J.eval i ∧
    ∃ (z : (keys i) → (coin i) → L) (Z : L → (tr i) → (tr i)),
      (∀ l, Builds (wire i) (pull (Z l) (wire i)) (B.eval i)) ∧
      ∀ s r, V s r = Z (z s r) (low i s r)

theorem small (hl : Hard u.dim) (P B J : Polynomial ℕ) (D : ∀ i, offer i)
    (hd : Small D P) (V : ∀ i, family i) (hv : ∀ᶠ i in atTop, Available u B J i (V i)) :
    negligible (fun i ↦ ENNReal.ofReal (distance u i (D i) (V i))) := by
  obtain ⟨ε,he,h⟩ := menu u hl P B J
  have ha := NativeFlip.zero_to_ideal
    (Tangent.Clique.Direct.MaskCell.Block.Dimension.raise_dimension u.upper hl) P D hd
  have hb := NativeTriangle.cost_small m
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add
    (negligible_ofReal_add ha (negligible_ofReal_add hb
      (negligible_ofReal_add hb SparseFlip.small_loss))) he)
  filter_upwards [smaller,NativeTriangle.narrow_eventually,h,hv] with i hi hn hr ht
  apply ENNReal.ofReal_le_ofReal
  refine (bound u i hi hn (D i) (V i)).trans (add_le_add le_rfl ?_)
  obtain ⟨L,hL,hN,hj,z,Z,hz,he'⟩ := ht
  simp_rw [residual,he']
  exact hr L hj z (fun _ ↦ D i) Z (fun _ ↦ hd i) hz

end

/-! ## A comparison on any inverse polynomial fraction of inputs -/

section

variable (u : AnchoredHint.Range)
local notation "keys" i:arg => Bits (DimFamily.len (useRange u) i)
local notation "tr" i:arg => NativeTriangle.Table (useRange u) i
local notation "adv" i:arg D:arg => advantage (native i) (dimension i) (publicSamples i) (fresh i) D

local notation "coin" i:arg => Associated.Coins (useRange u) i

local notation "offer" i:arg => ViewObserver i
local notation "family" i:arg => (keys i) → (coin i) → (tr i)

noncomputable def fraction (i : ℕ) (D : offer i) (V : family i) (t : ℝ) :=
  𝔼 s, 𝔼 r, if gap u i D V s r ≤ t then (1:ℝ) else 0

noncomputable def average (i : ℕ) (D : offer i) (V : family i) :=
  𝔼 s, 𝔼 r, gap u i D V s r

theorem distance_nn (i : ℕ) (D : offer i) (V : family i) : 0 ≤ distance u i D V :=
  Finset.expect_nonneg fun _ _ ↦ Finset.expect_nonneg fun _ _ ↦ abs_nonneg _

theorem fraction_to_bound (i : ℕ) (D : offer i) (V : family i) (t : ℝ) (p : ℕ)
    (h : 1 ≤ (p:ℝ) * fraction u i D V t) :
    adv i D ≤ t + p * distance u i D V := by
  by_cases ha : adv i D ≤ t
  · exact ha.trans (le_add_of_nonneg_right (mul_nonneg (by positivity) (distance_nn u i D V)))
  have hb : fraction u i D V t * (adv i D - t) ≤ distance u i D V := by
    rw [fraction,distance,Finset.expect_mul]
    refine Finset.expect_le_expect fun s _ ↦ ?_
    rw [Finset.expect_mul]
    refine Finset.expect_le_expect fun r _ ↦ ?_
    split
    · rw [one_mul]
      exact (sub_le_sub_left (by assumption) _).trans (le_abs_self _)
    rw [zero_mul]
    exact abs_nonneg _
  have hc := mul_le_mul_of_nonneg_right h (sub_nonneg.mpr (le_of_not_ge ha))
  rw [one_mul,mul_assoc] at hc
  exact sub_le_iff_le_add'.mp (hc.trans (mul_le_mul_of_nonneg_left hb (by positivity)))

theorem average_le (i : ℕ) (D : offer i) (V : family i) :
    average u i D V ≤ adv i D + distance u i D V := by
  have h (s : keys i) (r : coin i) :
      gap u i D V s r ≤ adv i D + |adv i D - gap u i D V s r| := by
    linarith only [neg_le_abs (adv i D - gap u i D V s r)]
  have hv := Finset.expect_le_expect (s := Finset.univ) fun s _ ↦
    Finset.expect_le_expect (s := Finset.univ) fun r _ ↦ h s r
  simp only [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty] at hv
  exact hv

theorem most (i : ℕ) (D : offer i) (V : family i) (t : ℝ) (ht : 0 < t)
    (h : 2 * average u i D V ≤ t) :
    1 ≤ 2 * fraction u i D V t := by
  have he : (1 - fraction u i D V t) * t ≤ average u i D V := by
    rw [average,fraction,← Finset.expect_const (ι := keys i) Finset.univ_nonempty (1:ℝ),
      ← Finset.expect_sub_distrib,Finset.expect_mul]
    refine Finset.expect_le_expect fun s _ ↦ ?_
    rw [← Finset.expect_const (ι := coin i) Finset.univ_nonempty (1:ℝ),
      ← Finset.expect_sub_distrib,Finset.expect_mul]
    refine Finset.expect_le_expect fun r _ ↦ ?_
    split
    · simpa only [Finset.expect_const Finset.univ_nonempty,sub_self,zero_mul] using
        (show 0 ≤ gap u i D V s r from abs_nonneg _)
    rw [sub_zero,one_mul]
    exact le_of_not_ge (by assumption)
  apply le_of_mul_le_mul_right _ ht
  linarith only [he,h]

end

/-! ## A score criterion without agreement of the phases -/

section

variable (u : AnchoredHint.Range)
local notation "keys" i:arg => Bits (DimFamily.len (useRange u) i)
local notation "tr" i:arg => NativeTriangle.Table (useRange u) i
local notation "low" i:arg s:arg r:arg => Associated.build (useRange u) i s false r
local notation "adv" i:arg D:arg => advantage (native i) (dimension i) (publicSamples i) (fresh i) D

local notation "coin" i:arg => Associated.Coins (useRange u) i

local notation "offer" i:arg => ViewObserver i
local notation "family" i:arg => (keys i) → (coin i) → (tr i)

/-- At each precision the circuits and the inverse polynomial frequency
may change. The comparison concerns a single stored observer. -/
def Frequent (D : ∀ i, offer i) :=
  ∀ a : ℕ, ∃ (B J Q : Polynomial ℕ) (V : ∀ i, family i),
    (∀ᶠ i in atTop, Available u B J i (V i)) ∧
    ∀ᶠ i in atTop, 1 ≤ ((Q.eval i:ℕ):ℝ) * fraction u i (D i) (V i) (1/(i:ℝ)^(a+1))

theorem test_iff (hl : Hard u.dim) (P : Polynomial ℕ) (D : ∀ i, offer i) (hd : Small D P) :
    negligible (fun i ↦ ENNReal.ofReal (adv i (D i))) ↔ Frequent u D := by
  constructor
  · intro h a
    let V : ∀ i, family i := fun i s r ↦ low i s r
    have hv : ∀ᶠ i in atTop, Available u 0 1 i (V i) :=
      Eventually.of_forall fun i ↦
        ⟨Unit,inferInstance,inferInstance,by simp,fun _ _ ↦ (),
          fun _ ↦ id,by simp only [Polynomial.eval_zero]; exact fun _ ↦ NativeCoupled.identity _,
          fun _ _ ↦ rfl⟩
    have ht := small u hl P 0 1 D hd V hv
    have he := negligible_of_le
      (fun i ↦ ENNReal.ofReal_le_ofReal (average_le u i (D i) (V i)))
      (negligible_ofReal_add h ht)
    have hn (i) : 0 ≤ average u i (D i) (V i) :=
      Finset.expect_nonneg fun _ _ ↦ Finset.expect_nonneg fun _ _ ↦ abs_nonneg _
    have hc := (negligible_ofReal_iff hn).mp he (a+1)
    refine ⟨0,1,2,V,hv,?_⟩
    filter_upwards [hc.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
      eventually_ge_atTop 1] with i hi hi'
    simp only [Polynomial.eval_ofNat,Nat.cast_ofNat]
    apply most u i _ _ _ (by positivity)
    rw [le_div_iff₀ (by positivity)]
    change (i:ℝ)^(a+1) * average u i (D i) (V i) < 1/2 at hi
    linarith only [hi]
  intro h
  let g := fun i ↦ adv i (D i)
  have hg (i) : 0 ≤ g i := abs_nonneg _
  apply (negligible_ofReal_iff hg).mpr
  intro a
  obtain ⟨B,J,Q,V,hv,hq⟩ := h a
  have he := scaled Q (small u hl P B J D hd V hv)
  have ht := (negligible_ofReal_iff (fun i ↦ mul_nonneg (Nat.cast_nonneg (Q.eval i))
    (distance_nn u i (D i) (V i)))).mp he a
  have hc := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).add ht
  rw [zero_add] at hc
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hc (Eventually.of_forall fun i ↦ mul_nonneg (by positivity) (hg i)) ?_
  filter_upwards [hq,eventually_ge_atTop 1] with i hi hp
  have hh := mul_le_mul_of_nonneg_left
    (fraction_to_bound u i (D i) (V i) _ (Q.eval i) hi) (by positivity : 0 ≤ (i:ℝ)^a)
  rw [mul_add,show (i:ℝ)^a * (1/(i:ℝ)^(a+1)) = 1/(i:ℝ) by rw [pow_succ]; field_simp] at hh
  exact hh

theorem circular_iff (hl : Hard u.dim) :
    Circular ↔ ∀ (P : Polynomial ℕ) (D : ∀ i, offer i), Small D P → Frequent u D :=
  ⟨fun h P D hd ↦ (test_iff u hl P D hd).mp (h P D hd),
   fun h P D hd ↦ (test_iff u hl P D hd).mpr (h P D hd)⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.ChosenCorrection
