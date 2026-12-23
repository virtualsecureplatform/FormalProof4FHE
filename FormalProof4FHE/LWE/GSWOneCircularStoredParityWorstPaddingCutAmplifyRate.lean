import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutAmplifyBudget

/-! # Uniform computational control at a square-root index -/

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
local notation "noise" => fun (b : ℕ) (x : Edge k → Fin (2*b+1)) (j : Edge k) ↦ (integerBox k b x j : T)

def dim (i : ℕ) := dimension (atRoot i)

theorem enough_width (hk : 1 ≤ k) : ww ≤ width (atRoot k) := by
  rw [Disclosure.Selective.Counts.high_width k hk]
  unfold width scale
  have h := square_bound k
  exact le_trans (by omega : 2*(k+1)+2*(k+1) ≤ atRoot k ^ 2)
    (Nat.pow_le_pow_left (Nat.le_succ _) _)

theorem secure (hl : Hard dimension) (J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (hk : (width i - cutoff i)+(width i - cutoff i) ≤ width (atRoot i))
        (r : Recycle.Coins (count (atRoot i)+count (atRoot i)) (Fintype.card (Edge i)))
        (σ : Order (dim i) i) (F : Prediction.Bits (dimension i - dim i) → System i → Bool),
        (∀ b, Builds (systemWires i) {F b} (J.eval i)) →
        |actual i hk r σ F - random i hk r (dim i) F| ≤ ε i := by
  let P := (work J).comp (Polynomial.X^2)
  choose G hg hm using fun i ↦ best_circuit i dimension (P.eval i)
  refine ⟨_,index_negligible (hl P G hg),?_⟩
  filter_upwards [smaller] with i hi
  intro hk r σ F hf
  obtain ⟨f,hf',ht⟩ := reduce i hk r σ F J hf
  exact ht.trans (hm (atRoot i) f (hf'.budget (work_bound i J hi (by have := square_bound i; omega))))

end Amplify

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
