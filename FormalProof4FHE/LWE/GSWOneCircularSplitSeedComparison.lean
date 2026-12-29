import FormalProof4FHE.LWE.GSWOneCircularSplitSeedTables

/-! # Changing the association between ordinary samples and their hints -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.SplitSeed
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

/-! ## Ordinary LWE covers an arbitrary correction selected by a short label -/

section

variable (m : DimFamily) (k : ℕ)
local notation "idx" => atRoot k
local notation "B" => narrowPrecision (atRoot k)
local notation "offer" => ViewObserver k
local notation "ok" => atRoot k ≤ k
local notation "wire" => StoredParity.Circuit.wires k

local notation "pad" => Core.pad (NativeTriangle.split m k)
local notation "rho" => StoredParity.Circuit.Correction.Worst.loss k
local notation "ideal" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)

local notation "jury" => TableShift.jury m k
local notation "pen" D:arg Z:arg x:arg =>
  SparseBlank.error k (TableShift.jury m k D Z) (Core.pad (NativeTriangle.split m k) x)

variable {S R J : Type} [Fintype S] [Fintype R] [Fintype J]
variable (X : S → Bits (m.len k)) (Y Z : S → R → NativeTriangle.Table m k)
    (label : S → J) (W : J → R → NativeTriangle.Table m k)
local notation "price" => MaskLift.bill m k (fun x r ↦ rows.symm (Prod.fst (Y x r)))
local notation "bits" => PrecisionGates.twoWidths (atRoot k)
local notation "Funs" => NativeTriangle.Table m k × NativeTriangle.Table m k → ProbComp Bool

def Matches (flag : Bool) :=
  ∀ x r, ∃ f, Bounded m k f ∧ Y x r = table m k (rows.symm (Y x r).1) (X x) f flag

noncomputable def distance (D : offer) (c : ℝ) :=
  𝔼 x, 𝔼 r, |value m k D (Y x r) (Z x r) - c|

noncomputable def difference (F : Funs) :=
  𝔼 x, 𝔼 r, (Pr[= true | F (Y x r,Z x r)].toReal -
    Pr[= true | F (Y x r,W (label x) r)].toReal)

theorem matched [Nonempty S] [Nonempty R] (hk : ok) (he : B ≤ 2^idx) (D : offer)
    (hy : Matches m k X Y false) (hz : Matches m k X Z true) :
    distance m k Y Z D (BareTriangle.realMean k D) ≤ price + rho := by
  have h (x r) :
      |value m k D (Y x r) (Z x r) - BareTriangle.realMean k D| ≤
        charge m k (rows.symm (Y x r).1) + rho := by
    obtain ⟨f,hf,ey⟩ := hy x r
    obtain ⟨z,hs,ez⟩ := hz x r
    conv_lhs => rw [ey,ez]
    exact point m k hk he D _ _ _ _ _ hf hs
  have ht := Finset.expect_le_expect (s := Finset.univ) fun x _ ↦
    Finset.expect_le_expect (s := Finset.univ) fun r _ ↦ h x r
  simp only [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty] at ht
  exact ht

omit [Fintype R] in
theorem fee [Nonempty S] (P : Polynomial ℕ) {ε : ℝ}
    (h : JointCompression.Close k bits ((SparseFlip.budget (TableShift.budget P)).eval k) ε)
    (hx : TableShift.Valid m k S (Fintype.card J) X)
    (D : offer) (hd : Mixture wire D (P.eval k)) (r : R) :
    (𝔼 x, pen D (W (label x) r) (X x)) ≤ SparseBlank.price k bits ε := by
  obtain ⟨j,L,hL,hc,hi,hs⟩ := hx
  simp only [hL]
  exact SparseBlank.sparse k (TableShift.budget P) h L hc hi label hs
    (fun i ↦ jury D (W i r)) (fun i ↦ TableShift.gates m k P _ hd _)

theorem decoupled [Nonempty S] [Nonempty R] (hk : ok) (P : Polynomial ℕ) {ε : ℝ}
    (h : JointCompression.Close k bits ((SparseFlip.budget (TableShift.budget P)).eval k) ε)
    (hx : TableShift.Valid m k S (Fintype.card J) X) (hy : Matches m k X Y false)
    (D : offer) (hd : Mixture wire D (P.eval k)) :
    distance m k Y (fun x ↦ W (label x)) D (score ideal D) ≤
      price + SparseBlank.price k bits ε := by
  have hh (x r) :
      |value m k D (Y x r) (W (label x) r) - score ideal D| ≤
        charge m k (rows.symm (Y x r).1) + pen D (W (label x) r) (X x) := by
    obtain ⟨f,hf,ey⟩ := hy x r
    conv_lhs => rw [ey]
    exact marginal m k hk D _ _ _ hf _
  have ht := Finset.expect_le_expect (s := Finset.univ) fun x _ ↦
    Finset.expect_le_expect (s := Finset.univ) fun r _ ↦ hh x r
  simp only [Finset.expect_add_distrib] at ht
  refine ht.trans (add_le_add le_rfl ?_)
  rw [Finset.expect_comm]
  exact Finset.expect_le Finset.univ_nonempty fun r _ ↦ fee m k X label W P h hx D hd r

end

/-! ## Comparing two conditional scores with the original security game -/

section

variable (m : DimFamily) (k : ℕ)
local notation "g" => native k
local notation "pub" => publicSamples k
local notation "offer" => ViewObserver k

local notation "ideal" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)

variable {S R J : Type} [Fintype S] [Fintype R] [Fintype J]
variable (X : S → Bits (m.len k)) (Y Z : S → R → NativeTriangle.Table m k)
    (label : S → J) (W : J → R → NativeTriangle.Table m k)

omit [Fintype J] in
theorem combine [Nonempty S] [Nonempty R] (D : offer) :
    |difference m k Y Z label W (judge m k D) - MaskLift.target k D| ≤
      distance m k Y Z D (BareTriangle.realMean k D) +
      distance m k Y (fun x ↦ W (label x)) D (score ideal D) := by
  let left := fun x r ↦ value m k D (Y x r) (Z x r) - BareTriangle.realMean k D
  let right := fun x r ↦ value m k D (Y x r) (W (label x) r) - score ideal D
  have hh : |𝔼 x, 𝔼 r, (left x r - right x r)| ≤
      (𝔼 x, 𝔼 r, |left x r|) + 𝔼 x, 𝔼 r, |right x r| := by
    rw [← Finset.expect_add_distrib]
    refine (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect fun x _ ↦ ?_)
    rw [← Finset.expect_add_distrib]
    exact (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect fun r _ ↦ abs_sub _ _)
  unfold left right at hh
  simp_rw [show ∀ x r, value m k D (Y x r) (Z x r) - BareTriangle.realMean k D -
      (value m k D (Y x r) (W (label x) r) - score ideal D) =
    (value m k D (Y x r) (Z x r) - value m k D (Y x r) (W (label x) r)) -
      MaskLift.target k D from fun _ _ ↦ sub_sub_sub_comm _ _ _ _] at hh
  simp only [difference,value,distance,Finset.expect_sub_distrib,
    Finset.expect_const Finset.univ_nonempty] at hh ⊢
  exact hh

omit [Fintype J] in
theorem compare [Nonempty S] [Nonempty R] (D : offer) :
    abs (advantage g (dimension k) pub (fresh k) D -
      |difference m k Y Z label W (judge m k D)|) ≤
      TableSeed.error k D + (distance m k Y Z D (BareTriangle.realMean k D) +
        distance m k Y (fun x ↦ W (label x)) D (score ideal D)) := by
  refine (abs_sub_le _ _ _).trans (add_le_add (MaskLift.endpoints k D) ?_)
  rw [abs_sub_comm]
  exact (abs_abs_sub_abs_le _ _).trans (combine m k Y Z label W D)

end

/-! ## The same and decoupled games for families of polynomial observers -/

section

variable (m : DimFamily) {S R J : ℕ → Type} [∀ i, Fintype (S i)] [∀ i, Fintype (R i)]
    [∀ i, Fintype (J i)] [∀ i, Nonempty (R i)] (X : ∀ i, S i → Bits (m.len i))
    (Y Z : ∀ i, S i → R i → NativeTriangle.Table m i) (label : ∀ i, S i → J i)
    (W : ∀ i, J i → R i → NativeTriangle.Table m i)
local notation "fair" i:arg => GSWOneCircular.ideal (native i) (dimension i) (publicSamples i)
local notation "adv" i:arg D:arg =>
  advantage (native i) (dimension i) (publicSamples i) (fresh i) D
local notation "other" i:arg => fun x ↦ W i (label i x)
local notation "changeAt" i:arg D:arg =>
  difference m i (Y i) (Z i) (label i) (W i) (judge m i D)

def Within (J : ℕ → Type) [∀ i, Fintype (J i)] :=
  ∀ᶠ i in atTop, Nonempty (S i) ∧ TableShift.Valid m i (S i) (Fintype.card (J i)) (X i)

def Good := MaskLift.Cheap m (fun i x r ↦ rows.symm (Y i x r).1)

def Source (flag : Bool) := ∀ᶠ i in atTop, Matches m i (X i) (Y i) flag

theorem other_secret (hl : Hard twoWidths) (hx : Within m X J)
    (ha : Good m Y) (hy : Source m X Y false)
    (P : Polynomial ℕ) (D : ∀ i, ViewObserver i) (hd : Small D P) :
    negligible (fun i ↦ ENNReal.ofReal
      (distance m i (Y i) (other i) (D i) (score (fair i) (D i)))) := by
  obtain ⟨δ,he,hu⟩ := BinaryAux.transfer twoWidths twoWidths_fits hl
    (SparseFlip.budget (TableShift.budget P))
  unfold Good MaskLift.Cheap at ha
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add ha (SparseBlank.price_small he))
  filter_upwards [hu,smaller,hx,hy] with i hi hk hx' hy'
  let _ := hx'.1
  exact ENNReal.ofReal_le_ofReal
    (decoupled m i (X i) _ _ _ hk P hi hx'.2 hy' (D i) (hd i))

theorem same_secret (hs : ∀ᶠ i in atTop, Nonempty (S i))
    (ha : Good m Y) (hy : Source m X Y false) (hz : Source m X Z true)
    (D : ∀ i, ViewObserver i) :
    negligible (fun i ↦ ENNReal.ofReal
      (distance m i (Y i) (Z i) (D i) (BareTriangle.realMean i (D i)))) := by
  unfold Good MaskLift.Cheap at ha
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add ha SparseFlip.small_loss)
  filter_upwards [smaller,NativeTriangle.narrow_eventually,hs,hy,hz] with i hi he hs' hy' hz'
  exact ENNReal.ofReal_le_ofReal (matched m i (X i) _ _ hi he _ hy' hz')

theorem close (hl : Hard twoWidths) (hx : Within m X J)
    (ha : Good m Y) (hy : Source m X Y false) (hz : Source m X Z true)
    (P : Polynomial ℕ) (D : ∀ i, ViewObserver i) (hd : Small D P) :
    negligible (fun i ↦ ENNReal.ofReal (abs (adv i (D i) - |changeAt i (D i)|))) := by
  have hb := NativeFlip.zero_to_ideal
    (Tangent.Clique.Direct.MaskCell.Block.Dimension.raise_dimension twoWidths_fits hl) P D hd
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add hb (negligible_ofReal_add
    (same_secret m X Y Z (hx.mono fun _ h ↦ h.1) ha hy hz D)
    (other_secret m X Y label W hl hx ha hy P D hd)))
  filter_upwards [hx] with i hi
  let _ := hi.1
  exact ENNReal.ofReal_le_ofReal (compare m i _ _ _ _ (D i))

end

/-! ## Equivalence for the hidden association between the two tables -/

section

variable (m : DimFamily) {S R J : ℕ → Type} [∀ i, Fintype (S i)] [∀ i, Fintype (R i)]
    [∀ i, Fintype (J i)] [∀ i, Nonempty (R i)] (X : ∀ i, S i → Bits (m.len i))
    (Y Z : ∀ i, S i → R i → NativeTriangle.Table m i) (label : ∀ i, S i → J i)
    (W : ∀ i, J i → R i → NativeTriangle.Table m i)
local notation "changeAt" i:arg D:arg =>
  difference m i (Y i) (Z i) (label i) (W i) (judge m i D)

theorem circular_iff (hl : Hard twoWidths) (hx : Within m X J)
    (ha : Good m Y) (hy : Source m X Y false) (hz : Source m X Z true) :
    Circular ↔ ∀ (P : Polynomial ℕ) (D : ∀ i, ViewObserver i), Small D P →
      negligible (fun i ↦ ENNReal.ofReal |changeAt i (D i)|) := by
  constructor
  · intro hc P D hd
    refine negligible_of_le ?_ (negligible_ofReal_add (hc P D hd)
      (close m X Y Z label W hl hx ha hy hz P D hd))
    intro i
    apply ENNReal.ofReal_le_ofReal
    apply sub_le_iff_le_add'.mp
    rw [abs_sub_comm]
    exact le_abs_self _
  intro hc P D hd
  refine negligible_of_le ?_ (negligible_ofReal_add (hc P D hd)
    (close m X Y Z label W hl hx ha hy hz P D hd))
  intro i
  exact ENNReal.ofReal_le_ofReal (sub_le_iff_le_add'.mp (le_abs_self _))

theorem independent_iff (hl : Hard twoWidths) (hx : BareTriangle.Ready m X)
    (ha : Good m Y) (hy : Source m X Y false) (hz : Source m X Z true)
    (V : ∀ i, R i → NativeTriangle.Table m i) :
    Circular ↔ ∀ (P : Polynomial ℕ) (D : ∀ i, ViewObserver i), Small D P →
      negligible (fun i ↦ ENNReal.ofReal |difference m i (Y i) (Z i)
        (fun _ ↦ ()) (fun _ ↦ V i) (judge m i (D i))|) := by
  apply circular_iff m X Y Z (fun _ _ ↦ ()) (fun i _ ↦ V i) hl _ ha hy hz
  filter_upwards [hx] with i hi
  obtain ⟨hn,j,L,⟨hc,hi,he⟩,hx⟩ := hi
  exact ⟨hn,j,L,hx,hc,hi,by rwa [Fintype.card_unit]⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.SplitSeed
