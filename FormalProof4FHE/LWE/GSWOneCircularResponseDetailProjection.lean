import FormalProof4FHE.LWE.GSWOneCircularResponseBasisSecurity

/-! # Averaging the high response bits before checking one position -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.ResponseDetail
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

open NativeDiagonal (energy energy_rank energy_mean)
open ResponseBasis (Suffices perPair)
open DigitSlice (avg layer line)

/-! ## The response projection preserves the coefficient at one bit -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "RingK" => ZMod (modulus k)
local notation "Y" => Correction.Affine.Body k

local notation "Col" => Fin (count k)
local notation "Fun" => HelperEntropy.Observation k → ℝ

local notation "Raw" => HelperEntropy.Observation k

theorem idempotent (G : RingK → ℝ) (j : ℕ) :
    layer k j (layer k j G) 0 = layer k j G 0 := by
  have ho (a : RingK) : avg k (j+1) (layer k j G) a = layer k j G a := by
    unfold avg
    simp only [DigitSlice.discard,Finset.expect_const Finset.univ_nonempty]
  rw [DigitSlice.layer_half,ho,ho,DigitSlice.anti]
  ring

theorem unit_layer {G : RingK → ℝ} (hu : ∀ a, |G a| ≤ 1) (j : ℕ) :
    |layer k j G 0| ≤ 1 := by
  have ho (a : RingK) : |avg k (j+1) G a| ≤ 1 :=
    (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun _ _ ↦ hu _)
  rw [DigitSlice.layer_half,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
    ((abs_sub _ _).trans ((add_le_add (ho _) (ho _)).trans (by norm_num)))

def reply (F : Fun) (c : Col) (X : Raw) (a : RingK) := F (X.1,X.2 + Pi.single c a)

noncomputable def detail (F : Fun) (c : Col) (j : ℕ) : Fun :=
  fun X ↦ layer k j (reply k F c X) 0

theorem unit {F : Fun} (hu : ∀ X, |F X| ≤ 1) (c : Col) (j : ℕ) :
    ∀ X, |detail k F c j X| ≤ 1 := fun _ ↦ unit_layer k (fun _ ↦ hu _) j

theorem along (F : Fun) (s : Ks) (v : Y) (c : Col) (j : ℕ) :
    line k (detail k F c j) s v c = layer k j (line k F s v c) := by
  funext a
  simp only [line,IntervalBits.mass,detail,reply,frame,layer,avg,zero_add,Pi.single_add,← add_assoc,
    Finset.expect_sub_distrib]
  exact congrArg₂ (· - ·) (Finset.expect_comm _ _ _) (Finset.expect_comm _ _ _)

theorem coefficient_eq (F : Fun) (s : Ks) (c : Col) (j : ℕ) (v : Y) :
    coefficient k (detail k F c j) s c j v = coefficient k F s c j v := by
  rw [coefficient,DigitSlice.identity,along,idempotent,coefficient,DigitSlice.identity]

def Project (P : Fun → Col → ℕ → Prop) (F : Fun) (c : Col) (j : ℕ) :=
  P (detail k F c j) c j

theorem project {h : ℕ} {P : Fun → Col → ℕ → Prop} (hp : Suffices k h P) :
    Suffices k h (Project k P) := by
  intro F hF c t ht he v
  have hh := hp _ (unit k hF c t) c t ht he v
  simpa only [coefficient_eq] using hh

end

/-! ## The projected response is zero at any unused bit -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Y" => Correction.Affine.Body k
local notation "Mask" => PlantedMasks.Mask k

local notation "Col" => Fin (count k)
local notation "W" => width k
local notation "z" => (2 : ZMod (modulus k))
local notation "Fun" => HelperEntropy.Observation k → ℝ

def Omit (F : Fun) (c : Col) (j : ℕ) :=
  ∀ (A : Mask) (b b' : Y), (∀ u (t : Fin W), ¬(u = c ∧ t.val = j) →
    bitAt k (b u) t.val = bitAt k (b' u) t.val) → F (A,b) = F (A,b')

theorem at_cold {F : Fun} {c : Col} {j : ℕ} (hj : j < W) (ho : Omit k F c j)
    (A : Mask) (b : Y) (hb : bitAt k (b c) j = false) :
    F (A,b + Pi.single c (z^j)) = F (A,b) := by
  apply ho
  intro u t ht
  by_cases h : u = c
  · subst u
    rw [Pi.add_apply,Pi.single_eq_same]
    exact IntervalBits.other k _ hj t.isLt hb (fun he ↦ ht ⟨rfl,he⟩)
  simp [Pi.single_eq_of_ne h]

theorem zero_cold {F : Fun} {c : Col} {j : ℕ} (hj : j < W) (ho : Omit k F c j)
    (A : Mask) (b : Y) (hb : bitAt k (b c) j = false) :
    detail k F c j (A,b) = 0 := by
  unfold detail
  rw [DigitSlice.layer_half]
  suffices avg k (j+1) (reply k F c (A,b)) (0 + z^j) =
      avg k (j+1) (reply k F c (A,b)) 0 by rw [this,sub_self,zero_div]
  refine Finset.expect_congr rfl fun u _ ↦ ?_
  simp only [reply,zero_add,Pi.single_add,← add_assoc]
  rw [add_right_comm]
  exact at_cold k hj ho A _ (by rw [Pi.add_apply,Pi.single_eq_same,BitPlane.upper k _ _ hj,hb])

theorem advance (F : Fun) (c : Col) (j : ℕ) (A : Mask) (b : Y) :
    detail k F c j (A,b+Pi.single c (z^j)) = -detail k F c j (A,b) := by
  have he := DigitSlice.anti k j (reply k F c (A,b)) 0
  simpa only [detail,reply,layer,avg,zero_add,Pi.single_add,add_assoc] using he

theorem zero {F : Fun} {c : Col} {j : ℕ} (hj : j < W) (ho : Omit k F c j) :
    detail k F c j = (fun _ ↦ 0) := by
  funext X
  obtain ⟨A,b⟩ := X
  cases hb : bitAt k (b c) j
  · exact zero_cold k hj ho A b hb
  have hh : bitAt k ((b - Pi.single c (z^j) : Y) c) j = false := by
    rw [Pi.sub_apply,Pi.single_eq_same]
    exact BitPlane.cold k _ hj hb
  have he := advance k F c j A (b - Pi.single c (z^j))
  rw [sub_add_cancel,zero_cold k hj ho A _ hh,neg_zero] at he
  exact he

theorem unused (h : ℕ) : Suffices k h (Omit k) := by
  intro F _ c t ht ho v
  have he (s : Ks) : coefficient k F s c t (v s) = 0 := by
    rw [← coefficient_eq,zero k ht ho,coefficient,DigitSlice.identity]
    simp [layer,avg,line,IntervalBits.mass]
  simp only [he,abs_zero,Finset.expect_const Finset.univ_nonempty]
  positivity

end

end FormalProof4FHE.LWE.GSWOneCircular.ResponseDetail
