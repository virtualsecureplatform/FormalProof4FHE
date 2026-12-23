import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutPivotOffset

/-! # Subset-sum amplification with an arbitrary Boolean observation -/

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

variable {q : ℕ} [NeZero q]

variable {u : ℕ} [NeZero u]
local notation "PairMasks" => ShortMasks k u × ShortMasks k D
local notation "PairRows" => ShortRows k u × ShortRows k D

local notation "Tr" => ShortRows k (carryMod k) × ShortRows k D
local notation "Src" => carryWires k (carryMod k) (lowLength k) (upperLength k)



namespace Amplify
open Mini.Remix
variable {ℓ : ℕ}
local notation "ww" => ((width k - cutoff k)+(width k - cutoff k))
local notation "R" => ZMod (modulus ℓ)
local notation "M" => (count ℓ + count ℓ)
local notation "Big" => BatchTranscript R N M
local notation "Pads" => Masks (modulus ℓ) N M
local notation "Err" => Fin M → R
local notation "Full" => BatchTranscript R N E₀
local notation "Tape" => Recycle.Coins M E₀
local notation "slot" => Fintype.equivFin (Edge k)
local notation "Vec" => Recycle.Vec (modulus ℓ) N
local notation "Col" => Recycle.Col (modulus ℓ) N
local notation "wide" => width ℓ
local notation "raw" => batch (modulus ℓ) N M (width ℓ)
local notation "Thin" => ProbComp.sampleIID M (narrow ℓ)

theorem hash_mean {G : Type} [Fintype G] [DecidableEq G] [AddCommGroup G]
    [SampleableType G] {r m : ℕ} (F : Recycle.Table G m → Prop) :
    |(𝔼 X : Recycle.Table G r, 𝔼 c : Recycle.Coins r m, flag (F (Recycle.mix X c))) -
       (𝔼 Y, flag (F Y))| ≤ Recycle.cost r m (Fintype.card G) := by
  let K := fun (_ : Recycle.Table G r) (Y : Recycle.Table G m) ↦
    (pure (decide (F Y)) : ProbComp Bool)
  have h := (abs_probOutput_toReal_sub_le_tvDist _ _).trans (Recycle.hash K)
  have hq (X : Recycle.Table G r) (Y : Recycle.Table G m) :
      Pr[= true | K X Y].toReal = flag (F Y) := by
    by_cases hx : F Y <;> simp [K,flag,hx]
  rw [PartialSearch.event,PartialSearch.event] at h
  simpa only [PartialSearch.event,hq,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card,Finset.expect_const Finset.univ_nonempty] using h

theorem uniform_image {G H : Type} [Fintype G] [Fintype H] [AddCommGroup G] [AddCommGroup H]
    (p : G →+ H) (h : Function.Surjective p) (F : H → ℝ) :
    (𝔼 X, F (p X)) = 𝔼 Y, F Y := by
  have eq (a : H) : (𝔼 X, F (p X)) = 𝔼 X, F (p X + a) := by
    obtain ⟨b,rfl⟩ := h a
    symm
    apply Fintype.expect_equiv (Equiv.addRight b)
    intro X
    exact congrArg F (map_add p X b).symm
  calc
    _ = 𝔼 a : H, 𝔼 X, F (p X + a) := by
      simp_rw [← eq]
      rw [Finset.expect_const Finset.univ_nonempty]
    _ = _ := by
      rw [Finset.expect_comm]
      have ht (X : G) : (𝔼 a, F (p X + a)) = 𝔼 a, F a :=
        Fintype.expect_equiv (Equiv.addLeft (p X)) _ _ (fun _ ↦ rfl)
      simp_rw [ht]
      rw [Finset.expect_const Finset.univ_nonempty]

end Amplify

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
