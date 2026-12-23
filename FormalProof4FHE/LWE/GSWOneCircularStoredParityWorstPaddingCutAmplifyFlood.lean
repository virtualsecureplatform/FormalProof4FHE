import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutAmplifySignal

/-! # Absorbing any bounded correlated error by widening the interval -/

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

noncomputable def toll (k r B : ℕ) := 2 * (Fintype.card (Edge k):ℝ) * ((B:ℝ)/(2*r+1))

theorem flood (r B : ℕ) (e : NoiseT) (he : inBox k B e) (P : (NoiseT) → Prop) :
    (𝔼 x, flag (P (noise r x))) ≤
      (𝔼 y, flag (P (e + noise (r+B) y))) + toll k r B := by
  let v := Fintype.equivFin (Edge k)
  let a : BoxVec := fun i ↦ e (v.symm i)
  let F := fun x ↦ flag (P x)
  have h := ticket_embed r B a (fun i ↦ he (v.symm i)) (fun x ↦ F (unpackBox k x))
    (by intro x; unfold F flag; split <;> norm_num)
  have eq (x : BoxVec) : unpackBox k (a+x) = e + unpackBox k x := by
    funext j
    simp only [Pi.add_apply,unpackBox,a,v,Equiv.symm_apply_apply]
  have hu : Disclosure.Selective.Counts.share E₀ r B * (𝔼 x, F (noise r x)) ≤
      𝔼 y, F (e + noise (r+B) y) := by
    rw [integer_law k r F,integer_law k (r+B) (fun z ↦ F (e+z))]
    simpa only [eq,boxLaw] using h
  have ha : (𝔼 x, F (noise r x)) ≤ 1 :=
    Finset.expect_le Finset.univ_nonempty (by intro x _; unfold F flag; split <;> norm_num)
  have hn : 0 ≤ (𝔼 x, F (noise r x)) :=
    Finset.expect_nonneg (by intro x _; unfold F flag; split <;> norm_num)
  have ht := (mul_le_mul_of_nonneg_right (share_lower E₀ r B) hn).trans
    (mul_le_mul_of_nonneg_left ha (by positivity))
  unfold toll
  unfold F at hu ht
  linarith only [hu,ht]

end Amplify

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
