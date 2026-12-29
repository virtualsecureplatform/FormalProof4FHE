import FormalProof4FHE.LWE.GSWOneCircularVectorOnlyLinear

/-! # Comparing the fresh key with the full vector experiment -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.VectorOnly
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open TFHE.NoiseBounds
open Mini.Remix (atRoot smaller)
open NativeTriangle (DimFamily)
open Recycle (rows encode)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Shared.Bridge (prefix_law firstCols)
open AnchoredHint (attachOne)
open Mini.Remix (index_negligible)

open Tangent.Clique.Direct.Flip.Original (size size_eq)
open NativeTriangle (split_low split_large bits_fit scale_power)
open HelperEntropy (modulus_split)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

/-! ## Comparing the entire noisy observation with independent uniform words -/

section

variable (m : DimFamily) (k : ℕ) (L : Polynomial ℕ)
local notation "idx" => atRoot k
local notation "offer" => ViewObserver k
local notation "ok" => atRoot k ≤ k
local notation "b" => width (atRoot k) - 2*scale k
local notation "Keys" => Bits (m.len k)
local notation "eta" => NativeTriangle.cost m k

local notation "Mask" => Recycle.Table (Recycle.Vec (modulus (atRoot k)) (m.len k)) (Nat.choose (m.len k) 2)
local notation "Body" => Fin (Nat.choose (m.len k) 2) → ZMod (modulus (atRoot k))
local notation "ideal" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "loss" => Reduction.loss (errorCount (native k) (dimension k) (publicSamples k))
local notation "mag" => LatticeCrypto.centeredRepr
local notation "rho" => StoredParity.Circuit.Correction.Worst.loss k
local notation "reader" D:arg => BareTriangle.observer m k D
local notation "err" => (m.len k + 1) * Polynomial.eval k L
local notation "Orient" => Oriented.Plan (m.len k)
local notation "Rng" => Fin (Nat.choose (m.len k) 2) →
  Matrix (Fin (m.len k+1)) (Fin (m.len k+1)) (ZMod (modulus (atRoot k)))
local notation "cost" => 𝔼 A, TableSeed.charge m k A
local notation "other" => 𝔼 Y, TableSeed.total m k Y
local notation "test" => NativeTriangle.Table m k → ProbComp Bool
local notation "fair" F:arg => score ($ᵗ (NativeTriangle.Table m k)) F

noncomputable def mean (o : Orient) (s : Keys) (f : Body) (G : Mask) (tag : Bool) (F : test) :=
  𝔼 T : Rng, Pr[= true | F (response b o s f G T tag)].toReal

theorem mean_eq (o : Orient) (s : Keys) (f : Body) (G : Mask) (tag : Bool) (F : test) :
    mean m k o s f G tag F = 𝔼 A, Pr[= true | F (assemble b o s f G A tag)].toReal :=
  law b o s f G tag (fun X ↦ Pr[= true | F X].toReal)

theorem true_eq (o : Orient) (s : Keys) (f : Body) (G : Mask) (F : test) :
    mean m k o s f G true F =
      𝔼 A, Pr[= true | F (TableSeed.table m k A s (effective s f G) true)].toReal := by
  rw [mean_eq]
  refine Fintype.expect_equiv (Equiv.addRight (G + increment b o s true)) _ _ fun A ↦ ?_
  rw [adjusted,add_assoc]
  rfl

theorem actual (hk : ok) (he : err ≤ 2^idx) (D : offer)
    (o : Orient) (s : Keys) (f : Body) (G : Mask)
    (hf : ∀ c, (mag (f c)).natAbs ≤ L.eval k)
    (hg : ∀ c i, (mag (G c i)).natAbs ≤ L.eval k) :
    |mean m k o s f G true (reader D) - BareTriangle.realMean k D| ≤
      (fee m k L + (cost)) + rho := by
  have h := Finset.abs_expect_le Finset.univ fun A ↦
    Pr[= true | (reader D) (TableSeed.table m k A s (effective s f G) true)].toReal -
      BareTriangle.realMean k D
  rw [Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty] at h
  have hu := h.trans (Finset.expect_le_expect fun A _ ↦
    point m k L hk he D A s _ (small s f G hf hg))
  rw [Finset.expect_add_distrib,Finset.expect_add_distrib,
    Finset.expect_const Finset.univ_nonempty,Finset.expect_const Finset.univ_nonempty] at hu
  rw [true_eq]
  exact hu

theorem random (hk : ok) (D : offer) :
    |fair (reader D) - score ideal D| ≤ (other) := by
  have h := Finset.abs_expect_le Finset.univ fun A ↦
    Pr[= true | (reader D) A].toReal - score ideal D
  rw [Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty] at h
  have hx (F : test) : fair F = 𝔼 A, Pr[= true | F A].toReal := by
    rw [score,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
      ← Fintype.expect_eq_sum_div_card]
  rw [hx]
  exact h.trans (Finset.expect_le_expect fun A _ ↦ TableSeed.flat m k hk D A)

theorem compare (hk : ok) (he : err ≤ 2^idx) (D : offer)
    (o : Orient) (s : Keys) (f : Body) (G : Mask)
    (hf : ∀ c, (mag (f c)).natAbs ≤ L.eval k)
    (hg : ∀ c i, (mag (G c i)).natAbs ≤ L.eval k) :
    |(mean m k o s f G true (reader D) - fair (reader D)) - MaskLift.target k D| ≤
      (fee m k L + eta) + rho := by
  rw [MaskLift.target,sub_sub_sub_comm]
  refine (abs_sub _ _).trans ((add_le_add (actual m k L hk he D o s f G hf hg)
    (random m k hk D)).trans ?_)
  rw [add_right_comm,add_assoc (fee m k L)]
  exact add_le_add (add_le_add le_rfl (TableSeed.costs m k hk)) le_rfl

end

/-! ## The exact goal for any fixed orientation and bounded vector errors -/

section

variable (m : DimFamily)
local notation "len" i:arg => DimFamily.len m i
local notation "test" i:arg => NativeTriangle.Table m i → ProbComp Bool
local notation "wire" i:arg => NativeTriangle.signals m i
local notation "fair" i:arg F:arg => score ($ᵗ (NativeTriangle.Table m i)) F
local notation "adv" i:arg D:arg =>
  advantage (native i) (dimension i) (publicSamples i) (fresh i) D
local notation "readout" i:arg D:arg => BareTriangle.observer m i D
local notation "eta" i:arg => NativeTriangle.cost m i
local notation "rho" i:arg => StoredParity.Circuit.Correction.Worst.loss i
local notation "mag" => LatticeCrypto.centeredRepr

variable {S : ℕ → Type} [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)]
    (O : ∀ i, S i → Oriented.Plan (m.len i)) (X : ∀ i, S i → Bits (m.len i))
    (f : ∀ i, S i → TableSeed.Errors m i) (G : ∀ i, S i → TableSeed.Masks m i)

noncomputable def gap (i : ℕ) (tag : Bool) (F : test i) :=
  |(𝔼 z, mean m i (O i z) (X i z) (f i z) (G i z) tag F) - fair i F|

local notation "bias" i:arg D:arg => gap m O X f G i true (BareTriangle.observer m i D)

def SizeBound (L : Polynomial ℕ) : Prop :=
  ∀ᶠ i in atTop, ∀ z, (∀ c, (mag (f i z c)).natAbs ≤ L.eval i) ∧
    (∀ c j, (mag (G i z c j)).natAbs ≤ L.eval i)

theorem transfer (i : ℕ) (L : Polynomial ℕ) (hk : atRoot i ≤ i)
    (he : (m.len i+1)*L.eval i ≤ 2^(atRoot i))
    (hg : ∀ z, (∀ c, (mag (f i z c)).natAbs ≤ L.eval i) ∧
      (∀ c j, (mag (G i z c j)).natAbs ≤ L.eval i)) (D : ViewObserver i) :
    |adv i D - bias i D| ≤ TableSeed.error i D + ((fee m i L + eta i) + rho i) := by
  refine (abs_sub_le _ _ _).trans (add_le_add (MaskLift.endpoints i D) ?_)
  rw [abs_sub_comm,gap]
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [← Finset.expect_const (ι := S i) Finset.univ_nonempty (fair i (readout i D)),
    ← Finset.expect_sub_distrib,
    ← Finset.expect_const (ι := S i) Finset.univ_nonempty (MaskLift.target i D)]
  exact NativeBias.uniform_average _ _ fun z ↦
    compare m i L hk he D (O i z) (X i z) (f i z) (G i z) (hg z).1 (hg z).2

theorem close (hl : Hard dimension) {L : Polynomial ℕ} (hg : SizeBound m f G L)
    (P : Polynomial ℕ) (D : ∀ i, ViewObserver i) (hd : Small D P) :
    negligible (fun i ↦ ENNReal.ofReal |adv i (D i) - bias i (D i)|) := by
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add (NativeFlip.zero_to_ideal hl P D hd)
    (negligible_ofReal_add (negligible_ofReal_add (fee_small m L) (NativeTriangle.cost_small m))
      SparseFlip.small_loss))
  filter_upwards [smaller,room m L,hg] with i hi he hv
  exact ENNReal.ofReal_le_ofReal (transfer m O X f G i L hi he hv (D i))

theorem circular_iff (hl : Hard dimension) {L : Polynomial ℕ} (hg : SizeBound m f G L) :
    Circular ↔ ∀ (P : Polynomial ℕ) (D : ∀ i, ViewObserver i), Small D P →
      negligible (fun i ↦ ENNReal.ofReal (bias i (D i))) := by
  constructor
  · intro hc P D hd
    refine negligible_of_le ?_ (negligible_ofReal_add (hc P D hd)
      (close m O X f G hl hg P D hd))
    intro i
    apply ENNReal.ofReal_le_ofReal
    apply sub_le_iff_le_add'.mp
    rw [abs_sub_comm]
    exact le_abs_self _
  intro hc P D hd
  refine negligible_of_le ?_ (negligible_ofReal_add (hc P D hd)
    (close m O X f G hl hg P D hd))
  intro i
  exact ENNReal.ofReal_le_ofReal (sub_le_iff_le_add'.mp (le_abs_self _))

theorem sufficient (hl : Hard dimension) {L : Polynomial ℕ} (hg : SizeBound m f G L)
    (hs : ∀ (P : Polynomial ℕ) (F : ∀ i, test i),
      (∀ᶠ i in atTop, Mixture (wire i) (F i) (P.eval i)) →
      negligible (fun i ↦ ENNReal.ofReal (gap m O X f G i true (F i)))) :
    Circular := by
  rw [circular_iff m O X f G hl hg]
  intro P D hd
  exact hs (NativeTriangle.budget (SparseFlip.budget P)) (fun i ↦ readout i (D i))
    (smaller.mono fun i hi ↦ BareTriangle.efficient m i hi P (D i) (hd i))

end

end FormalProof4FHE.LWE.GSWOneCircular.VectorOnly
