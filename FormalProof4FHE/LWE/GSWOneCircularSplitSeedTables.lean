import FormalProof4FHE.LWE.GSWOneCircularMaskLiftSecurity
import FormalProof4FHE.LWE.GSWOneCircularTableShiftSymbols

/-! # Separate ordinary samples and quadratic hints -/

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

/-! ## Separate the ordinary seed from the correction input -/

section

variable {q p u v h l n d o : ℕ} [NeZero q] [NeZero p] [NeZero u] [NeZero v] [NeZero h] [NeZero l]
variable (e : Fin d ⊕ Fin o ≃ Fin n) (g : GSWGadget.Parameters q) (pub a : ℕ)
local notation "M" => errorCount g n pub
local notation "N" => d.choose 2
local notation "Mask" => Recycle.Table (Recycle.Vec p d) (d.choose 2)
local notation "Body" => Fin (d.choose 2) → ZMod p
local notation "Tri" => BatchTranscript (ZMod p) d (d.choose 2)
local notation "Funs" => BatchTranscript (ZMod q) d (errorCount g n pub) → ProbComp Bool
local notation "K" => Core.compiler e a g pub
local notation "G" => Restriction.internal e g pub
local notation "loss" => Reduction.loss (errorCount g n pub)
local notation "W" => UniformInterval.sample q
local notation "mag" => LatticeCrypto.centeredRepr

local notation "part" => NativeTriangle.correction e g pub a l

/-- The first table gives the low digits. Only the second supplies the correction. -/
def applyTo (l u v : ℕ) [NeZero u] [NeZero v] (R t : ℕ) (F : Funs)
    (Y Z : Tri) : ProbComp Bool :=
  NativeTriangle.test u v (W R t) (fun _ ↦ NativeTriangle.correction e g pub a l Z) F Y

omit [NeZero h] [NeZero l] in
theorem base (hp : p = v*h) (hq : q = u*v) (R t B : ℕ)
    (F : Funs) (A : Mask) (s : Bits d) (f : Body) (hf : ∀ i, (mag (f i)).natAbs ≤ B)
    (Z : Tri) :
    |Pr[= true | applyTo e g pub a l u v R t F (encode (binaryEmbed s) A f) Z].toReal -
      score (Tangent.Twin.fixed (W R t) M s) (move F (part Z))| ≤
      loss R t (NativeResize.movement d N u B) + TableSeed.realCost v M A :=
  TableSeed.real hp hq R t (fun _ ↦ part Z) F s A f B
    (fun i ↦ (NativeTriangle.low_small hp _).trans (hf i))

omit [NeZero h] in
theorem linked (hp : p = v*h) (hq : q = u*v) (hl : q = l*p) {b : ℕ}
    (ha : 2^a = l*2^b) (hg : g.base = 2)
    (R t B : ℕ) (hs : ∀ j : Fin g.levels, 2 ^ (j.val - a) * (l*B) ≤ 2^a)
    (F : Funs) (A C : Mask) (s : Bits d) (f z : Body)
    (hf : ∀ i, (mag (f i)).natAbs ≤ B) (hz : ∀ i, (mag (z i)).natAbs ≤ B) :
    |Pr[= true | applyTo e g pub a l u v R t F
        (TableSeed.entry b A s f false) (TableSeed.entry b C s z true)].toReal -
      score (BareTriangle.output e g pub R t s true) F| ≤
      (loss R t (NativeResize.movement d N u B) + TableSeed.realCost v M A) +
        loss R t (2^a) := by
  simp only [TableSeed.entry,Bool.false_eq_true,ite_false,add_zero,ite_true]
  refine (abs_sub_le _ _ _).trans (add_le_add (base e g pub a hp hq R t B F A s f hf _) ?_)
  unfold NativeTriangle.correction BareTriangle.output
  rw [NativeTriangle.raise_source hl s ha,ite_eq_left rfl]
  refine NativeTriangle.compiled_bound K G R t F s _ (2^a) ?_
  apply Core.compile_bound _ _ _ _ _ _ _ _ hg hs
  exact fun i ↦ (HelperEntropy.high_bound hl _).trans (Nat.mul_le_mul_left _ (hz i))

theorem fixed (R t : ℕ) (F : Funs) (s : Bits d) :
    score (Tangent.Twin.fixed (W R t) M s) F =
      score (BareTriangle.output e g pub R t s false) F := by
  simp only [score,Tangent.Twin.fixed,BareTriangle.output,Bool.false_eq_true,ite_false,
    Reduction.draw,Reduction.emit,zero_add,Pi.zero_apply,add_zero]

end

/-! ## The marginal and same-secret estimates at native parameters -/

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
local notation "Tr" => NativeTriangle.Table m k
local notation "Keys" => Bits (m.len k)
local notation "Outer" => Bits (dimension k - m.len k)
local notation "E" => NativeTriangle.split m k
local notation "join" => Restriction.join (NativeTriangle.split m k) Bool
local notation "reduce" => Restriction.reduce (NativeTriangle.split m k) (native k) (publicSamples k)

local notation "l" => HelperEntropy.padding k
local notation "v" => 2^(scale k + atRoot k)
local notation "u" => 2^(width k - (scale k + atRoot k))
local notation "Mask" => Recycle.Table (Recycle.Vec (modulus (atRoot k)) (m.len k)) (Nat.choose (m.len k) 2)
local notation "Body" => Fin (Nat.choose (m.len k) 2) → ZMod (modulus (atRoot k))
local notation "rand" => SparseFlip.randomize k
local notation "pad" => Core.pad (NativeTriangle.split m k)
local notation "rho" => StoredParity.Circuit.Correction.Worst.loss k
local notation "ideal" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "loss" => Reduction.loss (errorCount (native k) (dimension k) (publicSamples k))

local notation "part" => NativeTriangle.correction (NativeTriangle.split m k)
  (native k) (publicSamples k) (cutoff k) (HelperEntropy.padding k)
local notation "jury" => TableShift.jury m k
local notation "pen" D:arg Z:arg x:arg =>
  SparseBlank.error k (TableShift.jury m k D Z) (Core.pad (NativeTriangle.split m k) x)

def judge (D : offer) : Tr × Tr → ProbComp Bool :=
  fun X ↦ applyTo E g pub a l u v rad retry (reduce (rand D)) X.1 X.2

noncomputable def value (D : offer) (Y Z : Tr) := Pr[= true | judge m k D (Y,Z)].toReal

theorem uniform (hk : ok) (D : offer) (Y Z : Tr) :
    |value m k D Y Z - score ideal D| ≤ TableSeed.total m k Y := by
  rw [← SparseFlip.fair_rotation k D]
  unfold score
  rw [← probOutput_congr rfl (Core.uniform_law E g pub (rand D))]
  exact TableSeed.fair (split_large k hk) (fresh k) (fun _ ↦ part Z) (reduce (rand D)) Y

theorem point (hk : ok) (he : B ≤ 2^idx) (D : offer) (A C : Mask) (s : Keys)
    (f z : Body) (hf : Bounded m k f) (hz : Bounded m k z) :
    |value m k D (table m k A s f false) (table m k C s z true) -
      BareTriangle.realMean k D| ≤ charge m k A + rho := by
  have h := linked E g pub a (split_low k hk) (split_large k hk) (modulus_split k hk)
    (scale_power k hk) rfl rad retry B (scales k hk he) (reduce (rand D)) A C s f z hf hz
  rw [BareTriangle.true_law] at h
  refine (abs_sub_le _ _ _).trans (add_le_add h ?_)
  have ht := PlantedMasks.uniform_bound
    (f := fun y : Outer ↦ FirstSecret.genuine k (rand D) (join (s,y)))
    («g» := fun _ ↦ BareTriangle.realMean k D)
    (fun y ↦ SparseFlip.real_bound k D (join (s,y)))
  rw [Finset.expect_const Finset.univ_nonempty] at ht
  simp only [FirstSecret.genuine,SparseFlip.genuine,SparseFlip.atNoise] at ht
  exact ht

theorem marginal (hk : ok) (D : offer) (A : Mask) (s : Keys) (f : Body)
    (hf : Bounded m k f) (Z : Tr) :
    |value m k D (table m k A s f false) Z - score ideal D| ≤
      charge m k A + pen D Z s := by
  have hb := base E g pub a («l» := l) (split_low k hk) (split_large k hk)
    rad retry B (reduce (rand D)) A s f hf Z
  rw [fixed E g pub,TableShift.jury_score] at hb
  simp only [value,judge,TableSeed.table,TableSeed.entry,Bool.false_eq_true,ite_false,add_zero]
  refine (abs_sub_le _ _ _).trans (add_le_add (hb.trans ?_) ?_)
  · exact le_add_of_nonneg_right (by unfold Reduction.loss; positivity)
  rw [← TableShift.fair_jury m k D Z]
  exact le_rfl

end

end FormalProof4FHE.LWE.GSWOneCircular.SplitSeed
