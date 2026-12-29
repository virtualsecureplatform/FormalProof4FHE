import FormalProof4FHE.LWE.GSWOneCircularTableSeedCompiler

/-! # One good mask for all inner keys and error tapes -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.TableSeed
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
open Recycle (mix encode rows pack)
open NativeTriangle (low test move down)
open NativeResize (liftTest loadBatch ready)
open LeftoverHash (binarySubsetSum)

/-! ## Shared estimates for the smaller native triangle -/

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
local notation "b" => width (atRoot k) - 2*scale k
local notation "Tr" => NativeTriangle.Table m k
local notation "Keys" => Bits (m.len k)
local notation "E" => NativeTriangle.split m k
local notation "reduce" => Restriction.reduce (NativeTriangle.split m k) (native k) (publicSamples k)
local notation "eta" => NativeTriangle.cost m k
local notation "compiled" => NativeTriangle.observer m k

local notation "l" => HelperEntropy.padding k
local notation "v" => 2^(scale k + atRoot k)
local notation "u" => 2^(width k - (scale k + atRoot k))
local notation "M" => errorCount (native k) (dimension k) (publicSamples k)
local notation "d" => m.len k
local notation "pairs" => Nat.choose (m.len k) 2
local notation "Mask" => Recycle.Table (Recycle.Vec (modulus (atRoot k)) (m.len k)) (Nat.choose (m.len k) 2)
local notation "Body" => Fin (Nat.choose (m.len k) 2) → ZMod (modulus (atRoot k))
local notation "ideal" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "loss" => Reduction.loss (errorCount (native k) (dimension k) (publicSamples k))
local notation "mag" => LatticeCrypto.centeredRepr

abbrev Masks := Mask
abbrev Errors := Body
def Bounded (f : Body) := ∀ i, (mag (f i)).natAbs ≤ B
def table (A : Mask) (s : Keys) (f : Body) (flag : Bool) : Tr := entry b A s f flag

noncomputable def charge (A : Mask) :=
  (loss rad retry (NativeResize.movement d pairs u B) + realCost v M A) + loss rad retry (2^a)

noncomputable def total (X : Tr) := fairCost v M X

theorem costs (hk : ok) :
    (𝔼 A, charge m k A) + (𝔼 X, total m k X) ≤ eta := by
  unfold charge total NativeTriangle.cost NativeTriangle.realCost
  rw [Finset.expect_add_distrib,Finset.expect_add_distrib,
    Finset.expect_const Finset.univ_nonempty,Finset.expect_const Finset.univ_nonempty]
  exact add_le_add (add_le_add (add_le_add le_rfl
    (mask_mean (split_low k hk))) le_rfl) (table_mean (split_low k hk))

theorem at_mask (hk : ok) (he : B ≤ 2^idx) (D : offer) (A : Mask) (s : Keys)
    (f : Body) (hf : Bounded m k f) (flag : Bool) :
    |Pr[= true | compiled D (table m k A s f flag)].toReal -
      score (BareTriangle.output E g pub rad retry s flag) (reduce D)| ≤ charge m k A := by
  exact point E g pub a (split_low k hk) (split_large k hk) (modulus_split k hk)
    (scale_power k hk) (pow_dvd_pow 2 (bits_fit k hk).1) rfl rad retry B
    (scales k hk he) (reduce D) A s f hf flag

theorem at_key (hk : ok) (he : B ≤ 2^idx) (D : offer) (A : Mask) (s : Keys)
    (f : Body) (hf : Bounded m k f) :
    |Pr[= true | compiled D (table m k A s f true)].toReal -
      TriangleBit.suffix m k D s| ≤ charge m k A := by
  have h := at_mask m k hk he D A s f hf true
  rw [BareTriangle.true_law] at h
  simp only [TriangleBit.suffix,FirstSecret.genuine,SparseFlip.genuine,SparseFlip.atNoise]
  exact h

theorem uniform (hk : ok) (D : offer) (X : Tr) :
    |Pr[= true | compiled D X].toReal - score ideal D| ≤ total m k X := by
  unfold score
  rw [← probOutput_congr rfl (Core.uniform_law E g pub D)]
  exact fair (split_large k hk) (fresh k) (NativeTriangle.correction E g pub a l)
    (reduce D) X

end

/-! ## A simultaneous comparison to the original stored games -/

section

variable (m : DimFamily) (k : ℕ)
local notation "idx" => atRoot k
local notation "B" => narrowPrecision (atRoot k)
local notation "g" => native k
local notation "pub" => publicSamples k
local notation "offer" => ViewObserver k
local notation "ok" => atRoot k ≤ k
local notation "Tr" => NativeTriangle.Table m k
local notation "Keys" => Bits (m.len k)
local notation "Outer" => Bits (dimension k - m.len k)
local notation "join" => Restriction.join (NativeTriangle.split m k) Bool
local notation "raw" => NativeTriangle.Table m k → ProbComp Bool

local notation "Mask" => Recycle.Table (Recycle.Vec (modulus (atRoot k)) (m.len k)) (Nat.choose (m.len k) 2)
local notation "Body" => Fin (Nat.choose (m.len k) 2) → ZMod (modulus (atRoot k))
local notation "rand" => SparseFlip.randomize k
local notation "pad" => Core.pad (NativeTriangle.split m k)
local notation "rho" => StoredParity.Circuit.Correction.Worst.loss k
local notation "ideal" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "reader" => BareTriangle.observer m k

theorem genuine (hk : ok) (he : B ≤ 2^idx) (D : offer) (A : Mask) (s : Keys)
    (f : Body) (hf : Bounded m k f) :
    |Pr[= true | reader D (table m k A s f true)].toReal -
      BareTriangle.realMean k D| ≤ charge m k A + rho := by
  refine (abs_sub_le _ _ _).trans (add_le_add (at_key m k hk he (rand D) A s f hf) ?_)
  have ht := PlantedMasks.uniform_bound
    (f := fun y : Outer ↦ FirstSecret.genuine k (rand D) (join (s,y)))
    («g» := fun _ ↦ BareTriangle.realMean k D)
    (fun y ↦ SparseFlip.real_bound k D (join (s,y)))
  rw [Finset.expect_const Finset.univ_nonempty] at ht
  exact ht

theorem ordinary (hk : ok) (he : B ≤ 2^idx) (D : offer) (A : Mask) (s : Keys)
    (f : Body) (hf : Bounded m k f) :
    |Pr[= true | reader D (table m k A s f false)].toReal - score ideal D| ≤
      charge m k A + SparseBlank.error k (BareTriangle.test m k D) (pad s) := by
  refine (abs_sub_le _ _ _).trans (add_le_add (at_mask m k hk he (rand D) A s f hf false) ?_)
  rw [BareTriangle.ordinary,← BareTriangle.ideal_score m k D]
  exact le_rfl

theorem flat (hk : ok) (D : offer) (X : Tr) :
    |Pr[= true | reader D X].toReal - score ideal D| ≤ total m k X := by
  rw [← SparseFlip.fair_rotation k D]
  exact uniform m k hk (rand D) X

noncomputable def error (D : offer) :=
  |score (zero g (dimension k) pub (fresh k)) D - score ideal D|

noncomputable def gap (A : Mask) (s : Keys) (f : Body) (X : Tr) (F : raw) :=
  |Pr[= true | F (table m k A s f true)].toReal - Pr[= true | F X].toReal|

theorem compare (hk : ok) (he : B ≤ 2^idx) (D : offer) (A : Mask) (s : Keys)
    (f : Body) (hf : Bounded m k f) (X : Tr) :
    |advantage g (dimension k) pub (fresh k) D - gap m k A s f X (reader D)| ≤
      (charge m k A + total m k X) + (rho + error k D) := by
  have hx : score (GSWOneCircular.real g (dimension k) pub (fresh k)) D =
      BareTriangle.realMean k D := by
    rw [← NativeMeasure.real_law]
    exact Finset.expect_congr rfl fun s _ ↦ (FirstSecret.genuine_law k D s).symm
  change abs (abs (score (GSWOneCircular.real g (dimension k) pub (fresh k)) D -
    score (zero g (dimension k) pub (fresh k)) D) - gap m k A s f X (reader D)) ≤ _
  rw [hx,gap]
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [sub_sub_sub_comm]
  have hr := genuine m k hk he D A s f hf
  rw [abs_sub_comm] at hr
  have hc := flat m k hk D X
  rw [abs_sub_comm] at hc
  refine (abs_sub _ _).trans ((add_le_add hr
    ((abs_sub_le _ _ _).trans (add_le_add (le_refl (error k D)) hc))).trans ?_)
  exact le_of_eq (by ring)

end

/-! ## A single fixed mask for both comparison inputs -/

section

variable (m : DimFamily) (k : ℕ)
local notation "ok" => atRoot k ≤ k
local notation "Tr" => NativeTriangle.Table m k
local notation "eta" => NativeTriangle.cost m k

local notation "v" => 2^(scale k + atRoot k)
local notation "Mask" => Recycle.Table (Recycle.Vec (modulus (atRoot k)) (m.len k)) (Nat.choose (m.len k) 2)
local notation "Body" => Fin (Nat.choose (m.len k) 2) → ZMod (modulus (atRoot k))

def Good (A : Mask) (Y : Tr) := charge m k A + total m k Y ≤ eta

theorem simultaneous (hk : ok) :
    ∃ (A : Mask) (y : Body), Good m k A (rows A, y) := by
  have hb : (𝔼 A : Mask, 𝔼 y : Body, (charge m k A + total m k (rows A,y))) ≤ eta := by
    have ht : (𝔼 X, total m k X) = 𝔼 A : Mask, 𝔼 y : Body, total m k (rows A,y) := by
      rw [NativePad.avg_prod]
      exact (Fintype.expect_equiv rows _ _ (fun _ ↦ rfl)).symm
    simp only [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty]
    rw [← ht]
    exact costs m k hk
  obtain ⟨A,_,hA⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty hb
  obtain ⟨y,_,hy⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty hA
  exact ⟨A,y,hy⟩

theorem available :
    ∃ (A : ∀ i, Masks m i) (y : ∀ i, Errors m i),
      ∀ᶠ i in atTop, Good m i (A i) (rows (A i),y i) := by
  have h (i : ℕ) : ∃ (A : Masks m i) (y : Errors m i),
      atRoot i ≤ i → Good m i A (rows A, y) := by
    by_cases hi : atRoot i ≤ i
    · obtain ⟨A,y,ha⟩ := simultaneous m i hi
      exact ⟨A,y,fun _ ↦ ha⟩
    exact ⟨0,0,fun f ↦ False.elim (hi f)⟩
  choose A y hy using h
  exact ⟨A,y,smaller.mono hy⟩

theorem congruent (A A' : Mask) (Y Y' : Tr) (ha : digits v A = digits v A')
    (hy : down v Y = down v Y') :
    Good m k A Y ↔ Good m k A' Y' := by
  simp only [Good,charge,realCost,total,fairCost,ha,hy]

end

/-! ## Equivalence for two deterministic inputs of the compiled test -/

section

variable (m : DimFamily) (A : ∀ i, Masks m i) (s : ∀ i, Bits (m.len i))
    (f : ∀ i, Errors m i) (Y : ∀ i, NativeTriangle.Table m i)
local notation "reader" i:arg D:arg => BareTriangle.observer m i D
local notation "adv" i:arg => advantage (native i) (dimension i) (publicSamples i) (fresh i)
local notation "amount" i:arg => gap m i (A i) (s i) (f i) (Y i)

theorem close (hl : Hard dimension)
    (ha : ∀ᶠ i in atTop, Good m i (A i) (Y i))
    (hf : ∀ᶠ i in atTop, Bounded m i (f i))
    (P : Polynomial ℕ) (D : ∀ i, ViewObserver i) (hd : Small D P) :
    negligible (fun i ↦ ENNReal.ofReal
      |(adv i) (D i) - (amount i) (reader i (D i))|) := by
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add (NativeTriangle.cost_small m)
    (negligible_ofReal_add SparseFlip.small_loss (NativeFlip.zero_to_ideal hl P D hd)))
  filter_upwards [smaller,NativeTriangle.narrow_eventually,ha,hf] with i hi he hi' hf'
  exact ENNReal.ofReal_le_ofReal ((compare m i hi he _ _ _ _ hf' _).trans
    (add_le_add hi' le_rfl))

theorem circular_iff (hl : Hard dimension)
    (ha : ∀ᶠ i in atTop, Good m i (A i) (Y i))
    (hf : ∀ᶠ i in atTop, Bounded m i (f i)) :
    Circular ↔ ∀ (P : Polynomial ℕ) (D : ∀ i, ViewObserver i), Small D P →
      negligible (fun i ↦ ENNReal.ofReal ((amount i) (reader i (D i)))) := by
  constructor
  · intro hc P D hd
    refine negligible_of_le ?_ (negligible_ofReal_add (hc P D hd)
      (close m A s f Y hl ha hf P D hd))
    intro i
    apply ENNReal.ofReal_le_ofReal
    apply sub_le_iff_le_add'.mp
    rw [abs_sub_comm]
    exact le_abs_self _
  intro hc P D hd
  refine negligible_of_le ?_ (negligible_ofReal_add (hc P D hd)
    (close m A s f Y hl ha hf P D hd))
  intro i
  exact ENNReal.ofReal_le_ofReal (sub_le_iff_le_add'.mp (le_abs_self _))

end

end FormalProof4FHE.LWE.GSWOneCircular.TableSeed
