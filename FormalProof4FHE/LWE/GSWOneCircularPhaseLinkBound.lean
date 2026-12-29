import FormalProof4FHE.LWE.GSWOneCircularPhaseLinkCorrection

/-! # One error estimate for every mismatched key -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PhaseLink
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open Extrapolate (score)
open TFHE.NoiseBounds
open Mini.Remix (atRoot smaller)
open NativeTriangle (DimFamily split_low split_large bits_fit scale_power scales)
open HelperEntropy (modulus_split)
open Recycle (rows encode)
open TableSeed (charge table Masks Errors Bounded)
open NativeTriangle (move)
open PrecisionGates (twoWidths twoWidths_fits)

open TableShift (phase)
open SplitSeed (judge Matches distance)

/-! ## Accounting for the law of the correction phase -/

section

variable (m : DimFamily) (k : ℕ)
local notation "offer" => ViewObserver k
local notation "ok" => atRoot k ≤ k
local notation "wire" => StoredParity.Circuit.wires k

local notation "pad" => Core.pad (NativeTriangle.split m k)
local notation "ideal" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)

local notation "jury" => TableShift.jury m k
local notation "pen" D:arg Z:arg x:arg =>
  SparseBlank.error k (TableShift.jury m k D Z) (Core.pad (NativeTriangle.split m k) x)

variable {S R J : Type} [Fintype S] [Fintype R] [Fintype J]
variable (X : S → Bits (m.len k)) (Y Z : S → R → NativeTriangle.Table m k)
    (label : S → J) (W : J → R → NativeTriangle.Table m k)
local notation "price" => MaskLift.bill m k (fun x r ↦ rows.symm (Prod.fst (Y x r)))
local notation "bits" => PrecisionGates.twoWidths (atRoot k)

local notation "Mean" => (Fin (Nat.choose (m.len k) 2) → ZMod (modulus (atRoot k))) → ℝ

/-- Only the phase is compared, separately at each first secret. -/
def Represented :=
  ∀ x (F : Mean), (𝔼 r, F (phase (X x) (Z x r))) = 𝔼 r, F (phase (X x) (W (label x) r))

omit [Fintype S] [Fintype J] in
theorem same (hk : ok) (hr : Represented m k X Z label W) (D : offer) (x : S) :
    (𝔼 r, discrepancy m k D (X x) (phase (X x) (Z x r))) =
      𝔼 r, pen D (W (label x) r) (X x) := by
  rw [hr x (discrepancy m k D (X x))]
  exact Finset.expect_congr rfl fun r _ ↦ canonical m k hk D (X x) _

theorem finite [Nonempty S] [Nonempty R] (hk : ok) (P : Polynomial ℕ) {ε : ℝ}
    (h : JointCompression.Close k bits ((SparseFlip.budget (TableShift.budget P)).eval k) ε)
    (hx : TableShift.Valid m k S (Fintype.card J) X) (hy : Matches m k X Y false)
    (hr : Represented m k X Z label W) (D : offer) (hd : Mixture wire D (P.eval k)) :
    distance m k Y Z D (score ideal D) ≤ price + SparseBlank.price k bits ε := by
  have hh (x r) :
      |SplitSeed.value m k D (Y x r) (Z x r) - score ideal D| ≤
        charge m k (rows.symm (Y x r).1) + discrepancy m k D (X x) (phase (X x) (Z x r)) := by
    obtain ⟨f,hf,ey⟩ := hy x r
    conv_lhs => rw [ey]
    exact transport m k hk D _ _ _ hf _
  have ht := Finset.expect_le_expect (s := Finset.univ) fun x _ ↦
    Finset.expect_le_expect (s := Finset.univ) fun r _ ↦ hh x r
  simp only [Finset.expect_add_distrib,same m k X Z label W hk hr] at ht
  refine ht.trans (add_le_add le_rfl ?_)
  rw [Finset.expect_comm]
  exact Finset.expect_le Finset.univ_nonempty fun r _ ↦
    SplitSeed.fee m k X label W P h hx D hd r

end

/-! ## The score for an arbitrary pair of fixed secrets -/

section

variable (m : DimFamily) (k : ℕ)
local notation "idx" => atRoot k
local notation "B" => narrowPrecision (atRoot k)
local notation "offer" => ViewObserver k
local notation "ok" => atRoot k ≤ k
local notation "b" => width (atRoot k) - 2*scale k
local notation "Keys" => Bits (m.len k)
local notation "eta" => NativeTriangle.cost m k

local notation "pairs" => Nat.choose (m.len k) 2
local notation "Mask" => Recycle.Table (Recycle.Vec (modulus (atRoot k)) (m.len k)) (Nat.choose (m.len k) 2)
local notation "rho" => StoredParity.Circuit.Correction.Worst.loss k
local notation "ideal" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)

open GSWOneCircular.Associated (sample fill)
local notation "coins" => Associated.Coins m k
local notation "pool" => Fin (Nat.choose (m.len k) 2) → Associated.Tape (atRoot k)
local notation "high" t:arg w:arg => Associated.build m k t true w
local notation "low" s:arg r:arg => Associated.build m k s false r
local notation "ref" D:arg => score ideal D

noncomputable def rowCost (D : offer) (s : Keys) := 𝔼 v₀, discrepancy m k D s v₀

noncomputable def kernel (D : offer) (s t : Keys) :=
  score (sample m k s t) (judge m k D)

theorem average_charge (hk : ok) :
    (𝔼 r : coins, charge m k r.2) ≤ eta := by
  rw [NativePad.avg_prod]
  simp only [Finset.expect_const Finset.univ_nonempty]
  exact MaskLift.uniform_charge m k hk

theorem off_row (s t : Keys) (hne : s ≠ t) (D : offer) :
    (𝔼 w : coins, discrepancy m k D s (phase s (high t w))) = rowCost m k D s := by
  rw [NativePad.avg_prod]
  have h (r : pool) :
      (𝔼 A : Mask, discrepancy m k D s (phase s (high t (r,A)))) =
        rowCost m k D s :=
    wrong s t hne (fill idx pairs r + Triangle.signal b t) (discrepancy m k D s)
  simp only [h,Finset.expect_const Finset.univ_nonempty]

theorem off (hk : ok) (D : offer) (s t : Keys) (hne : s ≠ t) :
    |kernel m k D s t - ref D| ≤ eta + rowCost m k D s := by
  have ht (r : coins) :
      |(𝔼 w, SplitSeed.value m k D (low s r) (high t w)) - ref D| ≤
        charge m k r.2 + rowCost m k D s := by
    have hh := Finset.abs_expect_le Finset.univ fun w ↦
      SplitSeed.value m k D (low s r) (high t w) - ref D
    rw [Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty] at hh
    refine hh.trans ?_
    have hr := Finset.expect_le_expect (s := Finset.univ) fun w _ ↦
      transport m k hk D r.2 s (fill idx pairs r.1)
        (fun _ ↦ Associated.bounded _ _) (high t w)
    rw [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty,off_row m k s t hne D] at hr
    exact hr
  have hx := Finset.abs_expect_le Finset.univ fun r ↦
    (𝔼 w, SplitSeed.value m k D (low s r) (high t w)) - ref D
  rw [Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty] at hx
  rw [kernel,Associated.expected]
  have hh := hx.trans (Finset.expect_le_expect fun r _ ↦ ht r)
  rw [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty] at hh
  exact hh.trans (add_le_add (average_charge m k hk) le_rfl)

theorem diagonal (hk : ok) (he : B ≤ 2^idx) (D : offer) (s : Keys) :
    |kernel m k D s s - BareTriangle.realMean k D| ≤ eta + rho := by
  have hh (r : coins) :
      |(𝔼 w, SplitSeed.value m k D (low s r) (high s w)) - BareTriangle.realMean k D| ≤
        charge m k r.2 + rho := by
    rw [← Finset.expect_const (ι := coins) Finset.univ_nonempty (BareTriangle.realMean k D)]
    exact NativeBias.uniform_average _ _ fun w ↦ SplitSeed.point m k hk he D r.2 w.2 s
      (fill idx pairs r.1) (fill idx pairs w.1)
        (fun _ ↦ Associated.bounded _ _) (fun _ ↦ Associated.bounded _ _)
  have hx := Finset.abs_expect_le Finset.univ fun r ↦
    (𝔼 w, SplitSeed.value m k D (low s r) (high s w)) - BareTriangle.realMean k D
  rw [Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty] at hx
  rw [kernel,Associated.expected]
  have hr := hx.trans (Finset.expect_le_expect fun r _ ↦ hh r)
  rw [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty] at hr
  exact hr.trans (add_le_add (average_charge m k hk) le_rfl)

end

/-! ## A single error estimate valid for every second key -/

section

variable (m : DimFamily) {S : ℕ → Type} [∀ i, Fintype (S i)]
    (X : ∀ i, S i → Bits (m.len i))
local notation "keys" i:arg => Bits (m.len i)
local notation "eta" i:arg => NativeTriangle.cost m i
local notation "see" i:arg D:arg x:arg t:arg => kernel m i D (X i x) t
local notation "fee" i:arg D:arg x:arg => rowCost m i D (X i x)
local notation "ref" i:arg D:arg =>
  score (GSWOneCircular.ideal (native i) (dimension i) (publicSamples i)) D
local notation "rate" i:arg D:arg => BareTriangle.realMean i D
local notation "rho" i:arg => StoredParity.Circuit.Correction.Worst.loss i

theorem small_row (hl : Hard twoWidths) (hx : BareTriangle.Ready m X)
    (P : Polynomial ℕ) (D : ∀ i, ViewObserver i) (hd : Small D P) :
    negligible (fun i ↦ ENNReal.ofReal (𝔼 x, fee i (D i) x)) := by
  obtain ⟨δ,he,hu⟩ := BinaryAux.transfer twoWidths twoWidths_fits hl
    (SparseFlip.budget (TableShift.budget P))
  refine negligible_of_eventuallyLE ?_ (SparseBlank.price_small he)
  filter_upwards [hu,smaller,hx] with i hi hk hr
  obtain ⟨hn,j,L,⟨hc,hi',he'⟩,hx⟩ := hr
  apply ENNReal.ofReal_le_ofReal
  unfold rowCost
  rw [Finset.expect_comm]
  refine Finset.expect_le Finset.univ_nonempty fun y _ ↦ ?_
  have ht := SplitSeed.fee m i (X i) (fun _ ↦ ()) (fun _ z ↦ (0,z)) P hi
    ⟨j,L,hx,hc,hi',by rwa [Fintype.card_unit]⟩ (D i) (hd i) y
  simp_rw [← canonical m i hk] at ht
  simpa only [TableShift.phase,vecMul_zero,sub_zero] using ht

theorem nonnegative (i : ℕ) (D : ViewObserver i) (s : keys i) : 0 ≤ rowCost m i D s :=
  Finset.expect_nonneg fun _ _ ↦ abs_nonneg _

noncomputable def bound (i : ℕ) (D : ViewObserver i) (x : S i) :=
  eta i + (rho i + fee i D x)

theorem small (hl : Hard twoWidths) (hx : BareTriangle.Ready m X)
    (P : Polynomial ℕ) (D : ∀ i, ViewObserver i) (hd : Small D P) :
    negligible (fun i ↦ ENNReal.ofReal (𝔼 x, bound m X i (D i) x)) := by
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add (NativeTriangle.cost_small m)
    (negligible_ofReal_add SparseFlip.small_loss (small_row m X hl hx P D hd)))
  filter_upwards [hx] with i hi
  let _ := hi.1
  simp only [bound,Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty,le_refl]

omit [∀ i, Fintype (S i)] in
theorem uniform_pair (i : ℕ) (hk : atRoot i ≤ i) (he : narrowPrecision (atRoot i) ≤ 2^atRoot i)
    (D : ViewObserver i) (x : S i) (t : keys i) :
    |see i D x t - (if X i x = t then rate i D else ref i D)| ≤ bound m X i D x := by
  split
  · rename_i h
    subst t
    exact (diagonal m i hk he D (X i x)).trans
      (add_le_add le_rfl (le_add_of_nonneg_right (nonnegative m i D _)))
  rename_i h
  exact (off m i hk D (X i x) t h).trans (add_le_add le_rfl
    (le_add_of_nonneg_left (by unfold StoredParity.Circuit.Correction.Worst.loss; positivity)))

theorem all_wrong (hl : Hard twoWidths) (hx : BareTriangle.Ready m X)
    (T : ∀ i, S i → Bits (m.len i)) (ht : ∀ᶠ i in atTop, ∀ x, X i x ≠ T i x)
    (P : Polynomial ℕ) (D : ∀ i, ViewObserver i) (hd : Small D P) :
    negligible (fun i ↦ ENNReal.ofReal (𝔼 x,
      |see i (D i) x (T i x) - ref i (D i)|)) := by
  refine negligible_of_eventuallyLE ?_ (small m X hl hx P D hd)
  filter_upwards [smaller,NativeTriangle.narrow_eventually,ht] with i hi he hh
  apply ENNReal.ofReal_le_ofReal
  refine Finset.expect_le_expect fun x _ ↦ ?_
  simpa only [ite_eq_right (hh x)] using uniform_pair m X i hi he (D i) x (T i x)

end

end FormalProof4FHE.LWE.GSWOneCircular.PhaseLink
