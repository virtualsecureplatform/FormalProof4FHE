import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutOuterNative

/-! # Projecting binary LWE at another parameter to the two-view row modulus -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate

variable (k : ℕ)

variable {n m d : ℕ}

open Disclosure.Selective.Counts (radixSize)
open TFHE.NoiseBounds
local notation "T" => ZMod (radixSize k * radixSize k)
local notation "NoiseT" => Edge k → T
local notation "N" => dimension k
local notation "E₀" => Fintype.card (Edge k)

local notation "Z" => ZMod (radixSize k)

local notation "D" => radixSize k

open Restriction Extrapolate
open Tangent.Clique.Direct.MaskCell.Block (Dimension.expand Dimension.prep)
open ProbeSpan (Order disclose)
local notation "M₀" => count k
local notation "Q₀" => modulus k
local notation "extBits" => Prediction.Bits (N-d)

open Disclosure.Selective.Counts (ticket_embed share share_lower)
open Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (eventually_small scaled)
local notation "mag" => LatticeCrypto.centeredRepr
local notation "BoxVec" => Fin (Fintype.card (Edge k)) → T

open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable {ℓ : ℕ}
local notation "ww" => ((width k - cutoff k)+(width k - cutoff k))
local notation "R" => ZMod (modulus ℓ)
local notation "M" => (count ℓ + count ℓ)
local notation "Big" => BatchTranscript R N M
local notation "Pads" => Masks (modulus ℓ) N M
local notation "Err" => Fin M → R
local notation "Places" => Edge k ↪ Fin M

def cross_trim (hk : ww ≤ width ℓ) : R →+* T :=
  ZMod.castHom (by
    rw [show D*D = 2^ww by rw [pow_add]; rfl,show modulus ℓ = 2^width ℓ by unfold modulus width; rfl]
    exact pow_dvd_pow 2 hk) T

theorem cross_trim_norm (hk : ww ≤ width ℓ) (x : R) : (mag (cross_trim k hk x)).natAbs ≤ (mag x).natAbs := by
  have h : ((mag x : ℤ) : T) = cross_trim k hk x := by
    rw [← map_intCast (cross_trim k hk),LatticeCrypto.centeredRepr_eq_valMinAbs,ZMod.coe_valMinAbs]
  rw [← h]
  exact centeredRepr_intCast_natAbs_le _

def cross_sampleEq (hk : ww ≤ width ℓ) (X : Big) (j : Fin M) : Equation k :=
  (fun i ↦ cross_trim k hk (X.1 i j),cross_trim k hk (X.2 j))

theorem cross_sample_phase (hk : ww ≤ width ℓ) (s : Secret k) (A : Pads) (e : Err) (j : Fin M) :
    let y := cross_sampleEq k hk (A,binaryEmbed s ᵥ* A + e) j
    y.2 = dotProduct (binaryEmbed s) y.1 + cross_trim k hk (e j) := by
  simp only [cross_sampleEq,Pi.add_apply,map_add,vecMul,dotProduct,map_sum,map_mul,binaryEmbed]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  split <;> simp

def cross_selected (hk : ww ≤ width ℓ) (slot : Places) : Pads →+ Coefficients k where
  toFun A j i := cross_trim k hk (A i (slot j))
  map_zero' := by funext j i; exact map_zero (cross_trim k hk)
  map_add' C E := by funext j i; exact map_add (cross_trim k hk) _ _

theorem cross_selected_onto (hk : ww ≤ width ℓ) (slot : Places) : Function.Surjective (cross_selected k hk slot) := by
  intro A
  let F := fun j i ↦ ((A j i).val : R)
  refine ⟨Matrix.of fun i j ↦ Function.extend slot F 0 j i,?_⟩
  funext j i
  change cross_trim k hk (Function.extend slot F 0 (slot j) i) = _
  rw [slot.injective.extend_apply]
  simp only [F,map_natCast,ZMod.natCast_zmod_val]

theorem cross_selected_uniform (hk : ww ≤ width ℓ) (slot : Places) (F : Coefficients k → ℝ) :
    (𝔼 C : Pads, F (cross_selected k hk slot C)) = 𝔼 A, F A := by
  let r := cross_selected k hk slot
  have h (A : Coefficients k) : (𝔼 C, F (r C)) = 𝔼 C, F (r C + A) := by
    obtain ⟨E,rfl⟩ := cross_selected_onto k hk slot A
    symm
    apply Fintype.expect_equiv (Equiv.addRight E)
    intro C
    exact congrArg F (map_add r C E).symm
  calc
    _ = 𝔼 A : Coefficients k, 𝔼 C, F (r C + A) := by
      simp_rw [← h]
      rw [Finset.expect_const Finset.univ_nonempty]
    _ = _ := by
      rw [Finset.expect_comm]
      have ht (C : Pads) : (𝔼 A, F (r C + A)) = 𝔼 A, F A :=
        Fintype.expect_equiv (Equiv.addLeft (r C)) _ _ (fun _ ↦ rfl)
      simp_rw [ht]
      rw [Finset.expect_const Finset.univ_nonempty]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
