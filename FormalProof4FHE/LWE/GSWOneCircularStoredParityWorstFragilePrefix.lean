import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveLinkSecurity
import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstHardFace
import FormalProof4FHE.LWE.GSWOneCircularAvoidCells
import FormalProof4FHE.LWE.GSWOneCircularLines
import FormalProof4FHE.LWE.GSWOneCircularSubset

/-! # A validator using only the unchanged public prefix -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Fragile
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent Tangent.Clique.Direct.Reorder.Block.Fixed
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Restriction
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public (verify verified)
open Correction.Affine.Rigidity.Public.Rows.Projection (depth)

variable (k : ℕ) (f : Guess k)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "g" => native k
local notation "PP" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "fixedKey" => fixedRealView (p := publicSamples k) (native k) (fresh k)

open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open IntervalCover.Circuit.Gates.Validation
open Correction.Affine.Rigidity.Public.Rows (rows index narrowBox accepts enough projection fraction)
open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (point_mix)

def prefixOK (X : Batch k) (s : Secret k) : Prop :=
  ∀ j : Fin (rows k), (LatticeCrypto.centeredRepr
    (X.2 (index k j) - StoredParity.center g PP X.1 s (index k j))).natAbs ≤ wideRadius k

theorem prefix_iff (X : Batch k) (s : Secret k) : prefixOK k X s ↔ accepts k X s := by
  have h (j : Fin (rows k)) : signal g PP s (index k j) = 0 :=
    GSWMixedRandomization.jointSignal_public _ _
      (Fin.castLE (Correction.Affine.Rigidity.Public.Rows.available k) j)
  simp only [prefixOK,StoredParity.center,Pi.add_apply,h,add_zero,accepts,narrowBox,
    Function.comp_apply,Pi.sub_apply]

def test (v : View k) : Bool :=
  let X := readView g (maskingView g v)
  decide (∀ j : Fin (rows k), (LatticeCrypto.centeredRepr
    (X.2 (index k j) - StoredParity.center g PP X.1 (f v) (index k j))).natAbs ≤ wideRadius k)

theorem test_iff (X : Batch k) : test k f (save X) = true ↔ accepts k X (f (save X)) := by
  simp only [test,readView_storeTranscript,decide_eq_true_eq]
  exact prefix_iff k _ _

def prefixTest : ViewObserver k := fun v ↦ pure (test k f v)

theorem prefix_size (P : Polynomial ℕ) (hf : Fits k f (P.eval k)) :
    Within (checkPoly P) k (prefixTest k f) := by
  unfold Within
  rw [check_eval]
  apply point_mix
  let F := fun x : View k ↦ readView g (maskingView g x)
  have hh : BatchSize (StoredParity.Circuit.wires k) (width k) F 0 := by
    constructor
    · intro i j
      apply Builds.wires
      rintro _ ⟨u,rfl⟩
      exact ⟨_,⟨(some i,j,u),rfl⟩,rfl⟩
    intro j
    apply Builds.wires
    rintro _ ⟨u,rfl⟩
    exact ⟨_,⟨(none,j,u),rfl⟩,rfl⟩
  have hq : modulus k = 2^width k := by unfold modulus; rfl
  have h := every (fun j x ↦ (LatticeCrypto.centeredRepr
    ((F x).2 (index k j) - StoredParity.center g PP (F x).1 (f x) (index k j))).natAbs ≤ wideRadius k)
    (fun j ↦ interval hq (residue g PP hq hh hf (index k j)) (wideRadius k))
  rw [Fintype.card_fin] at h
  have hr : rows k ≤ M := by simpa using Fintype.card_le_of_embedding (index k)
  convert h.budget (Nat.mul_le_mul_right _ hr) using 1
  congr 1
  funext x
  unfold test
  exact decide_eq_decide.mpr Iff.rfl
  rfl

theorem prefix_margin (hk : 3 ≤ k) :
    2^N * ((2*(wideRadius k:ℝ)+1)^rows k / (modulus k:ℝ)^rows k) ≤ (1/2:ℝ)^k := by
  have hp : 0 < wideRadius k := by unfold wideRadius GSWOneCircular.weight radius; positivity
  have hq : 0 < modulus k := by unfold modulus; positivity
  have he : 2^(k-2) * (2*wideRadius k+1) ≤ modulus k := by
    rw [← radius_eq k (by omega),show scale k = k-2+3 by unfold scale; omega,
      pow_add, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by norm_num; omega)
  rw [← mul_div_assoc,div_pow,one_pow,div_le_div_iff₀ (by positivity) (by positivity),one_mul,
    mul_right_comm,← pow_add]
  have h := enough k hk
  exact_mod_cast (Nat.mul_le_mul_right ((2*wideRadius k+1)^rows k)
    (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show N+k ≤ (k-2)*rows k by omega))).trans
    (by rw [pow_mul,← mul_pow]; exact Nat.pow_le_pow_left he _)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Fragile
