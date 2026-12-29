import FormalProof4FHE.LWE.GSWOneCircularFirstSecretEquivalence
import FormalProof4FHE.LWE.GSWOneCircularBareTriangleTransfer

/-! # One conditioned bit on a quadratic table of linear dimension -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.TriangleBit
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
open FirstSecret (bias slice polarity genuine)

/-! ## Transport of one binary coordinate through the triangular compiler -/

section

variable (m : DimFamily) (k : ℕ)
local notation "idx" => atRoot k
local notation "a" => cutoff k
local notation "B" => narrowPrecision (atRoot k)
local notation "g" => native k
local notation "pub" => publicSamples k
local notation "rad" => wideRadius k
local notation "retry" => retries k
local notation "offer" => ViewObserver k
local notation "ok" => atRoot k ≤ k
local notation "Keys" => Bits (m.len k)
local notation "Pos" => Fin (m.len k)
local notation "Outer" => Bits (dimension k - m.len k)
local notation "E" => NativeTriangle.split m k
local notation "join" => Restriction.join (NativeTriangle.split m k) Bool
local notation "reduce" => Restriction.reduce (NativeTriangle.split m k) (native k) (publicSamples k)
local notation "eta" => NativeTriangle.cost m k
local notation "compiled" => NativeTriangle.observer m k
local notation "view" => BareTriangle.view m k
local notation "raw" => NativeTriangle.Table m k → ProbComp Bool

def place (p : Pos) : Fin (dimension k) := E (.inl p)

noncomputable def mean (F : raw) (x : Keys) :=
  score (view x true) F

noncomputable def suffix (D : offer) (x : Keys) :=
  𝔼 y : Outer, genuine k D (join (x,y))

theorem direct (hk : ok) (he : B ≤ 2^idx) (D : offer) (x : Keys) :
    |mean m k (compiled D) x - score (BareTriangle.output E g pub rad retry x true) (reduce D)| ≤
      eta := by
  have ht := BareTriangle.point E g pub a (split_low k hk) (split_large k hk) (modulus_split k hk)
    (scale_power k hk) (pow_dvd_pow 2 (bits_fit k hk).1) rfl rad retry B (scales k hk he)
    (narrow idx) (narrow_support_bound idx) (reduce D) x true
  refine ht.trans ?_
  unfold NativeTriangle.cost
  exact le_add_of_nonneg_right (by unfold Recycle.cost; positivity)

theorem at_key (hk : ok) (he : B ≤ 2^idx) (D : offer) (x : Keys) :
    |mean m k (compiled D) x - suffix m k D x| ≤ eta := by
  have ht := direct m k hk he D x
  rw [BareTriangle.true_law] at ht
  simp only [suffix,FirstSecret.genuine,SparseFlip.genuine,SparseFlip.atNoise]
  exact ht

theorem split_bias (p : Pos) (D : offer) :
    bias p (suffix m k D) = bias (place m k p) (genuine k D) := by
  have hh := Fintype.expect_equiv (join)
    (fun z ↦ polarity p z.1 * genuine k D (join z))
    (fun s ↦ polarity (place m k p) s * genuine k D s) (by
      intro z
      simp only [place,polarity,Restriction.join,Equiv.coe_fn_mk,
        Equiv.symm_apply_apply,Sum.elim_inl])
  rw [← Finset.univ_product_univ,Finset.expect_product] at hh
  simpa only [FirstSecret.bias,suffix,Finset.mul_expect] using hh

theorem transfer (hk : ok) (he : B ≤ 2^idx) (p : Pos) (D : offer) :
    |bias p (mean m k (compiled D)) - bias (place m k p) (genuine k D)| ≤ eta := by
  rw [← split_bias]
  exact FirstSecret.change p _ _ (at_key m k hk he D)

end

/-! ## The one-coordinate triangular comparison for arbitrary polynomial observers -/

section

variable (m : DimFamily) (k : ℕ)
local notation "Keys" => Bits (m.len k)
local notation "Pos" => Fin (m.len k)
local notation "wire" => StoredParity.Circuit.wires k
local notation "view" => BareTriangle.view m k
local notation "raw" => NativeTriangle.Table m k → ProbComp Bool

/-- Both branches use the actual quadratic table. -/
noncomputable def conditional (p : Pos) (c : Bool) (F : raw) :=
  FirstSecret.slice p c (mean m k F)

noncomputable def gap (p : Pos) (F : raw) :=
  |conditional m k p false F - conditional m k p true F|

theorem conditional_eq (p : Pos) (c : Bool) (F : raw) :
    conditional m k p c F = 𝔼 x : Keys, score (view (Function.update x p c) true) F := rfl

end

section

variable (m : DimFamily) (p : ∀ i, Fin (m.len i))
local notation "obs" i:arg D:arg => NativeTriangle.observer m i D
local notation "table" i:arg => NativeTriangle.Table m i
local notation "wire" i:arg => NativeTriangle.signals m i
local notation "bitAt" i:arg => TriangleBit.place m i (p i)

theorem observer_iff (D : ∀ i, ViewObserver i) :
    negligible (fun i ↦ ENNReal.ofReal |FirstSecret.bias (bitAt i) (genuine i (D i))|) ↔
      negligible (fun i ↦ ENNReal.ofReal (gap m i (p i) (obs i (D i)))) := by
  have ht : negligible (fun i ↦ ENNReal.ofReal
      |FirstSecret.bias (p i) (mean m i (obs i (D i))) -
        FirstSecret.bias (bitAt i) (genuine i (D i))|) := by
    refine negligible_of_eventuallyLE ?_ (NativeTriangle.cost_small m)
    filter_upwards [smaller,NativeTriangle.narrow_eventually] with i hi he
    exact ENNReal.ofReal_le_ofReal (transfer m i hi he (p i) (D i))
  exact (FirstSecret.close ht).symm.trans
    (FirstSecret.conditional_iff p (fun i ↦ mean m i (obs i (D i))))

theorem circular_iff (hl : Hard dimension) :
    Circular ↔ ∀ (P : Polynomial ℕ) (D : ∀ i, ViewObserver i), Small D P →
      negligible (fun i ↦ ENNReal.ofReal (gap m i (p i) (obs i (D i)))) := by
  rw [FirstSecret.circular_iff (fun i ↦ bitAt i) hl]
  constructor
  · exact fun h P D hd ↦ (observer_iff m p D).mp (h P D hd)
  exact fun h P D hd ↦ (observer_iff m p D).mpr (h P D hd)

def Hidden :=
  ∀ (P : Polynomial ℕ) (F : ∀ i, table i → ProbComp Bool),
    (∀ᶠ i in atTop, Mixture (wire i) (F i) (P.eval i)) →
    negligible (fun i ↦ ENNReal.ofReal (gap m i (p i) (F i)))

theorem sufficient (hl : Hard dimension) (hh : Hidden m p) : Circular := by
  apply (circular_iff m p hl).mpr
  intro P D hd
  exact hh (NativeTriangle.budget P) (fun i ↦ NativeTriangle.observer m i (D i))
    (smaller.mono fun i hi ↦ NativeTriangle.efficient m i hi P _ (hd i))

end

def first (k : ℕ) : Fin (NativeTriangle.linear.len k) := by
  refine ⟨0,?_⟩
  change 0 < min (dimension k) (2*NativeTriangle.bits k+4)
  exact lt_min (lt_of_lt_of_le (by decide : 0 < 2) (ShortOrbit.room k)) (by omega)

theorem linear_iff (hl : Hard dimension) :
    Circular ↔ ∀ (P : Polynomial ℕ) (D : ∀ i, ViewObserver i), Small D P →
      negligible (fun i ↦ ENNReal.ofReal (gap NativeTriangle.linear i (first i)
        (NativeTriangle.observer NativeTriangle.linear i (D i)))) :=
  circular_iff NativeTriangle.linear first hl

theorem linear (hl : Hard dimension) (hh : Hidden NativeTriangle.linear first) : Circular :=
  sufficient _ _ hl hh

end FormalProof4FHE.LWE.GSWOneCircular.TriangleBit
