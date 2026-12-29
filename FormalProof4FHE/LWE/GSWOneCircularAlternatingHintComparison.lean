import FormalProof4FHE.LWE.GSWOneCircularAlternatingHintMatrices

/-! # The tagged and untagged linear observations at a fixed secret -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.AlternatingHint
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
open NativeTriangle (DimFamily split_low split_large bits_fit scale_power)
open HelperEntropy (modulus_split)
open Recycle (rows encode)
open TableSeed (charge table Masks Errors Bounded)
open PrecisionGates (twoWidths twoWidths_fits)

open TableShift (phase)
open SplitSeed (judge)

/-! ## Distinguishing ordinary responses in the presence of noisy linear observations -/

section

abbrev Source (m : DimFamily) (k : ℕ) :=
  Triangle.Index (m.len k) → Matrix (Fin (m.len k)) (Fin (m.len k)) (ZMod (modulus (atRoot k)))

abbrev Orientation (m : DimFamily) (k : ℕ) := Oriented.Plan (m.len k)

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
local notation "Outer" => Bits (dimension k - m.len k)
local notation "E" => NativeTriangle.split m k
local notation "join" => Restriction.join (NativeTriangle.split m k) Bool
local notation "reduce" => Restriction.reduce (NativeTriangle.split m k) (native k) (publicSamples k)

local notation "rand" => SparseFlip.randomize k
local notation "rho" => StoredParity.Circuit.Correction.Worst.loss k
local notation "ideal" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)

local notation "b" => width (atRoot k) - 2 * scale k
local notation "mag" => LatticeCrypto.centeredRepr
local notation "coins" => Associated.Coins m k
local notation "low" s:arg r:arg => Associated.build m k s false r
local notation "eta" => NativeTriangle.cost m k
local notation "base" D:arg => score (GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)) D
local notation "data" o:arg T:arg s:arg e:arg tag:arg =>
  hint (width (atRoot k) - 2 * scale k) o T s e tag
local notation "read" D:arg => judge m k D
local notation "test" => NativeTriangle.Table m k × NativeTriangle.Table m k → ProbComp Bool
local notation "real" D:arg => BareTriangle.realMean k D
local notation "fee" => 𝔼 A, charge m k A
local notation "other" => 𝔼 U, TableSeed.total m k U
variable (o : Orientation m k) (T : Source m k) (s : Bits (m.len k)) (e : Masks m k)

def Fits := ∀ c, (mag ((-(binaryEmbed s ᵥ* rows e)) c)).natAbs ≤ 2^idx

noncomputable def accept (flag : Bool) (F : test) :=
  𝔼 r : coins, Pr[= true | F (low s r, data o T s e flag)].toReal

noncomputable def random (Z : Tr) (F : test) :=
  𝔼 Y : Tr, Pr[= true | F (Y,Z)].toReal

/-- Compare real and uniform ordinary samples with the very same vector observations. -/
noncomputable def gap (flag : Bool) (F : test) :=
  accept m k o T s e flag F - random m k (data o T s e flag) F

theorem point (hk : ok) (D : offer) (r : coins) (he : Fits m k s e) :
    |SplitSeed.value m k D (low s r) (data o T s e true) - real D| ≤ charge m k r.2 + rho := by
  have h := compare E g pub a (split_low k hk) (split_large k hk) (modulus_split k hk)
    (scale_power k hk) rfl rad retry B (2^idx) (scales_high k hk) (reduce (rand D)) r.2 s
    (Associated.fill idx _ r.1) _ _ (fun _ ↦ Associated.bounded _ _) he (tagged b o T s e)
  rw [BareTriangle.true_law] at h
  refine (abs_sub_le _ _ _).trans (add_le_add h ?_)
  have ht := PlantedMasks.uniform_bound
    (f := fun y : Outer ↦ FirstSecret.genuine k (rand D) (join (s,y)))
    («g» := fun _ ↦ BareTriangle.realMean k D)
    (fun y ↦ SparseFlip.real_bound k D (join (s,y)))
  rw [Finset.expect_const Finset.univ_nonempty] at ht
  simp only [FirstSecret.genuine,SparseFlip.genuine,SparseFlip.atNoise] at ht
  exact ht

theorem uniform (hk : ok) (D : offer) (Z : Tr) :
    |random m k Z (read D) - base D| ≤ other := by
  rw [← Finset.expect_const (ι := Tr) Finset.univ_nonempty (base D)]
  unfold random
  rw [← Finset.expect_sub_distrib]
  exact (Finset.abs_expect_le _ _).trans
    (Finset.expect_le_expect fun Y _ ↦ SplitSeed.uniform m k hk D Y Z)

theorem mean_fee : (𝔼 r : coins, charge m k r.2) = (fee) := by
  rw [NativePad.avg_prod]
  simp only [Finset.expect_const Finset.univ_nonempty]

theorem tagged_real (hk : ok) (D : offer) (he : Fits m k s e) :
    |accept m k o T s e true (read D) - real D| ≤ (fee) + rho := by
  have h := Finset.abs_expect_le Finset.univ fun r : coins ↦
    SplitSeed.value m k D (low s r) (data o T s e true) - real D
  rw [Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty] at h
  have hh := h.trans (Finset.expect_le_expect fun r _ ↦ point m k o T s e hk D r he)
  rw [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty,mean_fee] at hh
  exact hh

theorem tagged_gap (hk : ok) (D : offer) (he : Fits m k s e) :
    |gap m k o T s e true (read D) - MaskLift.target k D| ≤ eta + rho := by
  rw [gap,MaskLift.target,sub_sub_sub_comm]
  refine (abs_sub _ _).trans ((add_le_add (tagged_real m k o T s e hk D he)
    (uniform m k hk D _)).trans ?_)
  rw [add_right_comm]
  exact add_le_add (TableSeed.costs m k hk) le_rfl

end

end

/-! ## Security with the original alternating matrices -/

section

variable (m : DimFamily) (k : ℕ)
local notation "idx" => atRoot k
local notation "offer" => ViewObserver k
local notation "ok" => atRoot k ≤ k

local notation "pad" => Core.pad (NativeTriangle.split m k)
local notation "ideal" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)

local notation "jury" => TableShift.jury m k
local notation "pen" D:arg Z:arg x:arg =>
  SparseBlank.error k (TableShift.jury m k D Z) (Core.pad (NativeTriangle.split m k) x)

local notation "coins" => Associated.Coins m k
local notation "low" s:arg r:arg => Associated.build m k s false r
local notation "eta" => NativeTriangle.cost m k
local notation "wire" => StoredParity.Circuit.wires k
local notation "bits" => PrecisionGates.twoWidths (atRoot k)
local notation "base" D:arg => score (GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)) D
local notation "data" o:arg T:arg s:arg e:arg tag:arg =>
  hint (width (atRoot k) - 2 * scale k) o T s e tag
local notation "read" D:arg => judge m k D
local notation "fee" => 𝔼 A, charge m k A
variable (o : Orientation m k) (T : Source m k) (s : Bits (m.len k)) (e : Masks m k)

theorem untagged (hk : ok) (D : offer) :
    |accept m k o T s e false (read D) - base D| ≤ (fee) + pen D (rows e,0) s := by
  have h := Finset.abs_expect_le Finset.univ fun r : coins ↦
    SplitSeed.value m k D (low s r) (data o T s e false) - base D
  rw [Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty] at h
  have hh := h.trans (Finset.expect_le_expect fun r _ ↦
    PhaseLink.transport m k hk D r.2 s (Associated.fill idx _ r.1)
      (fun _ ↦ Associated.bounded _ _) (data o T s e false))
  rw [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty,
    mean_fee,ordinary,PhaseLink.canonical m k hk] at hh
  exact hh

theorem plain_gap (hk : ok) (D : offer) :
    |gap m k o T s e false (read D)| ≤ eta + pen D (rows e,0) s := by
  refine (abs_sub_le _ (base D) _).trans ?_
  rw [abs_sub_comm (base D)]
  refine (add_le_add (untagged m k o T s e hk D) (uniform m k hk D _)).trans ?_
  rw [add_right_comm]
  exact add_le_add (TableSeed.costs m k hk) le_rfl

end

section

variable (m : DimFamily) (k : ℕ)
local notation "offer" => ViewObserver k
local notation "ok" => atRoot k ≤ k

local notation "eta" => NativeTriangle.cost m k
local notation "wire" => StoredParity.Circuit.wires k
local notation "bits" => PrecisionGates.twoWidths (atRoot k)
local notation "fee" => 𝔼 A, charge m k A
variable {S : Type} [Fintype S] [Nonempty S]
    (X : S → Bits (m.len k))
    (O : S → Orientation m k) (M : S → Source m k)
    (e : Masks m k)
local notation "plain" x:arg D:arg =>
  gap m k (O x) (M x) (X x) e false (judge m k D)

/-- The matrices and orientations can even be chosen after seeing the secret.
Only the independent additive offset enters the ordinary LWE bound. -/
theorem plain_mean (hk : ok) (P : Polynomial ℕ) {ε : ℝ}
    (h : JointCompression.Close k bits ((SparseFlip.budget (TableShift.budget P)).eval k) ε)
    (hx : TableShift.Valid m k S 1 X) (D : offer) (hd : Mixture wire D (P.eval k)) :
    (𝔼 x, |plain x D|) ≤ eta + SparseBlank.price k bits ε := by
  have ht := Finset.expect_le_expect (s := Finset.univ) fun x _ ↦
    plain_gap m k (O x) (M x) (X x) e hk D
  rw [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty] at ht
  exact ht.trans (add_le_add le_rfl (SplitSeed.fee m k X (fun _ ↦ ()) (fun _ _ ↦ (rows e,0))
    P h (by rwa [Fintype.card_unit]) D hd ()))

end

end FormalProof4FHE.LWE.GSWOneCircular.AlternatingHint
