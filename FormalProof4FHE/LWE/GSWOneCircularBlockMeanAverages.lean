import FormalProof4FHE.LWE.GSWOneCircularResponseDetailSecurity

/-! # Randomizing all reference coordinates in an arbitrary block -/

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

/-! ## Simultaneous randomization on an arbitrary block of pair directions -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "RingK" => ZMod (modulus k)
local notation "Y" => Correction.Affine.Body k
local notation "O" => ViewObserver k
local notation "SetK" => Finset (Fin (dimension k))
local notation "adj" => IntervalDepth.observe k (IntervalCover.noise k)
local notation "adv" => advantage (native k) (dimension k) (publicSamples k) (IntervalCover.noise k)
local notation "sig" => StoredParity.signal (native k) (publicSamples k)

local notation "z" => (2 : ZMod (modulus k))

local notation "base" => (width k - IntervalBits.band k)

abbrev Coins (H : SetK) := Pair k H → RingK

noncomputable def lift (H : SetK) (a : ℕ) (u : Coins k H) : Y :=
  ∑ p, (z^(base+a+1) * u p) • vector k p

theorem lift_add (H : SetK) (a : ℕ) (u v : Coins k H) :
    lift k H a (u+v) = lift k H a u + lift k H a v := by
  simp only [lift,Pi.add_apply,mul_add,add_smul,Finset.sum_add_distrib]

theorem lift_zero (H : SetK) (a : ℕ) : lift k H a 0 = 0 := by simp [lift]

noncomputable def average (H : SetK) (a : ℕ) (F : Y → ℝ) (v : Y) :=
  𝔼 u, F (v + lift k H a u)

theorem invariant (H : SetK) (a : ℕ) (F : Y → ℝ) (v : Y) (b : Coins k H) :
    average k H a F (v + lift k H a b) = average k H a F v := by
  refine Fintype.expect_equiv (Equiv.addLeft b) _ _ fun u ↦ ?_
  rw [Equiv.coe_addLeft,lift_add,add_assoc]

theorem commute (H H' : SetK) (a a' : ℕ) (F : Y → ℝ) :
    average k H a (average k H' a' F) = average k H' a' (average k H a F) := by
  funext v
  unfold average
  rw [Finset.expect_comm]
  exact Finset.expect_congr rfl fun _ _ ↦ Finset.expect_congr rfl fun _ _ ↦
    congrArg F (add_right_comm _ _ _)

theorem twice (H : SetK) (a : ℕ) (F : Y → ℝ) :
    average k H a (average k H a F) = average k H a F := by
  funext v
  exact (Finset.expect_congr rfl fun u _ ↦ invariant k H a F v u).trans
    (Finset.expect_const Finset.univ_nonempty _)

noncomputable def test (D : O) (s : Ks) (v : Y) := adj D s (sig s + v) - adj D s 0

noncomputable def profile (D : O) (v : Y) := 𝔼 s, test k D s v

theorem original (D : O) : adv D = |profile k D 0| := by
  simp only [IntervalGrid.advantage_eq,profile,test,add_zero]

end

/-! ## Averaging absorbs the entire local correction at fixed secret -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Y" => Correction.Affine.Body k
local notation "O" => ViewObserver k
local notation "adj" => IntervalDepth.observe k (IntervalCover.noise k)

local notation "base" => (width k - IntervalBits.band k)

local notation "pen" => IntervalBits.loss k (IntervalBits.band k)
variable {a j : ℕ} (e : LocalInterval.Partition k j) (ι : ParityGrid.Place j a)
local notation "T" => LocalInterval.block k e

theorem remove (hk : cutoff k ≤ base) (l s : Ks) (F : Y → ℝ) (v : Y) :
    average k T a F (v + delta k e ι l s) = average k T a F v := by
  obtain ⟨b,hb⟩ := ResponseBasis.decompose k e ι hk l s
  rw [hb]
  exact invariant k _ _ _ _ b

noncomputable def diff (D : O) (s : Ks) (v : Y) := adj D s v - adj D s 0

theorem discard (hk : cutoff k ≤ base) (D : O) (l s : Ks) (v : Y) :
    |average k T a (test k D s) v -
      average k T a (diff k D s) (proxy k e ι l s + v)| ≤ pen := by
  rw [← remove k e ι hk l s (diff k D s) (proxy k e ι l s + v)]
  unfold average
  rw [← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty ?_)
  intro u _
  rw [test,diff,sub_sub_sub_cancel_right,phases k e ι l s,
    show proxy k e ι l s + delta k e ι l s + low k T (band k) s + (v + lift k T a u) =
      proxy k e ι l s + v + delta k e ι l s + lift k T a u + low k T (band k) s by abel]
  exact IntervalBits.erase k T (band k) D s _

theorem one (hk : cutoff k ≤ base) (D : O) (l s : Ks) (v : Y) :
    |average k T a (test k D s) v| ≤
      pen + 𝔼 u, |diff k D s (proxy k e ι l s + v + lift k T a u)| := by
  refine (sub_le_iff_le_add.mp (abs_sub_abs_le_abs_sub _
    (average k T a (diff k D s) (proxy k e ι l s + v)))).trans ?_
  exact add_le_add (discard k e ι hk D l s v) (Finset.abs_expect_le _ _)

theorem translated (hk : 2 ≤ k) (v : Ks → Y)
    (hv : AffineOn k e ι (fun _ ↦ v)) (w : Y) :
    AffineOn k e ι (fun l s ↦ proxy k e ι l s + v s + w) := by
  intro l
  obtain ⟨A,u,ha⟩ := LocalLevels.affine k e ι hk l
  obtain ⟨B,b,hb⟩ := hv l
  refine ⟨A+B,u+b+w,?_⟩
  intro s hs
  simp only [ha s hs,hb s hs,vecMul_add]
  abel

end

/-! ## Uniformity over the other offsets, before averaging over secrets -/

section
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [Nonempty I] [Nonempty J] [Nonempty K]

theorem collect (f : I → J → ℝ) (g : I → J → K → ℝ) {p ε : ℝ}
    (hf : ∀ i j, f i j ≤ p + 𝔼 u, g i j u) (hg : ∀ u, (𝔼 i, 𝔼 j, g i j u) ≤ ε) :
    (𝔼 i, 𝔼 j, f i j) ≤ p + ε := by
  refine (Finset.expect_le_expect fun i _ ↦ Finset.expect_le_expect fun j _ ↦ hf i j).trans ?_
  simp only [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty]
  apply add_le_add le_rfl
  have he (i : I) : (𝔼 j, 𝔼 u, g i j u) = 𝔼 u, 𝔼 j, g i j u := Finset.expect_comm _ _ _
  simp only [he]
  rw [Finset.expect_comm]
  exact Finset.expect_le Finset.univ_nonempty fun u _ ↦ hg u

end

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Y" => Correction.Affine.Body k
local notation "O" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k

local notation "base" => (width k - IntervalBits.band k)

local notation "pen" => IntervalBits.loss k (IntervalBits.band k)
variable {a j : ℕ} (e : LocalInterval.Partition k j) (ι : ParityGrid.Place j a)
local notation "T" => LocalInterval.block k e
local notation "E" => LocalInterval.expand k e ι

theorem fixed (hk : 2 ≤ k) (hb : cutoff k ≤ base) {P : Polynomial ℕ} {ε : ℝ}
    (hp : Priced k j a P ε) (D : O) (hd : Mixture wire D (P.eval k))
    (v : Ks → Y) (hv : AffineOn k e ι (fun _ ↦ v)) :
    (𝔼 s, |average k T a (test k D s) (v s)|) ≤ pen + ε := by
  rw [ParityGrid.uniform k E]
  exact collect _ _ (fun l x ↦ one k e ι hb D l (encode E l x) (v (encode E l x)))
    (fun u ↦ hp e ι _ (translated k e ι hk v hv (lift k T a u)) D hd)

theorem finite (hk : 2 ≤ k) (hb : cutoff k ≤ base) {P : Polynomial ℕ} {ε : ℝ}
    (hp : Priced k j a P ε) (D : O) (hd : Mixture wire D (P.eval k))
    (v : Y) : |average k T a (profile k D) v| ≤ pen + ε := by
  have hh : AffineOn k e (ParityGrid.place j a) (fun _ _ ↦ v) := by
    intro l
    exact ⟨0,v,by simp⟩
  unfold average profile
  rw [Finset.expect_comm]
  exact (Finset.abs_expect_le _ _).trans (fixed k e _ hk hb hp D hd (fun _ ↦ v) hh)

end

end FormalProof4FHE.LWE.GSWOneCircular.BlockMean
