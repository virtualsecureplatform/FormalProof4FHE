import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftCycleProbeGates
import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstFragileCover

/-! # Testing correlation with any balanced function of the hidden bits -/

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
variable {r : ℕ → ℕ} (e : LayoutAt r k)


local notation "H" => HalfAt r k
local notation "I" => Fin (r k)
local notation "phaseAt" => Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.phase g PP
open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled point_mix signed_prod SignedCost)

variable (D : ViewObserver k) (Z : Batch k)

noncomputable def atShift (t : H) (s : Bits (r k)) :=
  Extrapolate.score (Twin.fixed (fresh k) M s) (onHalf g PP D e (pad e t + Z))

noncomputable def baseline := Extrapolate.score ($ᵗ H) (onHalf g PP D e Z)

theorem mean_shift (s : Bits (r k)) :
    (𝔼 t : H, atShift k e D Z t s) = baseline k e D Z := by
  unfold atShift baseline Extrapolate.score
  rw [← StoredParity.average]
  apply congrArg ENNReal.toReal
  apply probOutput_congr rfl
  rw [evalDist_bind_bind_swap]
  refine Eq.trans ?_ (SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero
    (Twin.fixed (fresh k) M s) (by simp) (($ᵗ H) >>= onHalf g PP D e Z))
  refine evalDist_bind_congr' _ fun x ↦ ?_
  have he : (fun t : H ↦ onHalf g PP D e (pad e t + Z) x) =
      fun t ↦ onHalf g PP D e Z (x+t) := by
    funext t
    simp only [onHalf,Tangent.Clique.Direct.Reorder.Block.Fixed.shifted,pad_sum,add_assoc]
  rw [he]
  exact evalDist_bind_bijective_uniform_cross (Equiv.addLeft x)
    (Equiv.addLeft x).bijective (onHalf g PP D e Z)

theorem shift_bound {ε : ℝ}
    (h : ∀ t : H, (𝔼 s, |diff k D e Z t s|) ≤ ε) (t : H) :
    (𝔼 s, |atShift k e D Z t s - baseline k e D Z|) ≤ ε + ε := by
  have ha (s : Bits (r k)) :
      |atShift k e D Z t s - baseline k e D Z| ≤
        |diff k D e Z t s| + 𝔼 u : H, |diff k D e Z u s| := by
    rw [← mean_shift k e D Z s]
    let y := Extrapolate.score (Twin.fixed (fresh k) M s) (onHalf g PP D e Z)
    have hv : atShift k e D Z t s - (𝔼 u : H, atShift k e D Z u s) =
        diff k D e Z t s - 𝔼 u : H, diff k D e Z u s := by
      change _ = (atShift k e D Z t s - y) - 𝔼 u : H, (atShift k e D Z u s - y)
      rw [Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty]
      ring
    rw [hv]
    exact (abs_sub _ _).trans (add_le_add le_rfl (Finset.abs_expect_le _ _))
  refine (Finset.expect_le_expect (fun s _ ↦ ha s)).trans ?_
  rw [Finset.expect_add_distrib]
  refine add_le_add (h t) ?_
  rw [Finset.expect_comm]
  exact Finset.expect_le Finset.univ_nonempty fun u _ ↦ h u

theorem balanced_bound {ε : ℝ}
    (h : ∀ t : H, (𝔼 s, |diff k D e Z t s|) ≤ ε) (t : H)
    (w : Bits (r k) → ℝ) (hw : ∀ s, |w s| = 1) (hz : (𝔼 s, w s) = 0) :
    |𝔼 s, w s * atShift k e D Z t s| ≤ ε + ε := by
  have he : (𝔼 s, w s * (atShift k e D Z t s - baseline k e D Z)) =
      𝔼 s, w s * atShift k e D Z t s := by
    simp only [mul_sub,Finset.expect_sub_distrib,← Finset.expect_mul,hz,zero_mul,sub_zero]
  rw [← he]
  refine (Finset.abs_expect_le _ _).trans ?_
  simp only [abs_mul,hw,one_mul]
  exact shift_bound k e D Z h t

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Fragile
