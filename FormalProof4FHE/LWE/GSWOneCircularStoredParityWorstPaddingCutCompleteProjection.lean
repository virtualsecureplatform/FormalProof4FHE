import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutRangeConsequence

/-! # Preservation of selected low entries after scaling -/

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


local notation "High" => ShortMasks k D
local notation "Rows" => ShortRows k D
local notation "Vec" => Fin m → Z

namespace Blur


def agreesBelow (p : Picks k) (h : u ∣ q) (A B : ShortMasks k q) :=
  ∀ j i, ZMod.castHom h (ZMod u) (A (p j) i) = ZMod.castHom h (ZMod u) (B (p j) i)

omit [NeZero u] in
theorem scaled_lower (t : ℕ) (hu : t*u = D) (h : u ∣ q) (x : ZMod q) :
    lower k ((t:T) * (x.val : ℕ)) =
      (t:Z) * ((ZMod.castHom h (ZMod u) x).val : ℕ) := by
  have hv : (ZMod.castHom h (ZMod u) x).val = x.val % u := by
    conv_lhs => arg 1; arg 2; rw [← ZMod.natCast_zmod_val x]
    rw [map_natCast,ZMod.val_natCast]
  have hz : (t:Z)*u = 0 := by rw [← Nat.cast_mul,hu,ZMod.natCast_self]
  rw [map_mul,map_natCast,map_natCast,hv]
  have he := congrArg (fun a : ℕ ↦ (t:Z) * a) (Nat.mod_add_div x.val u)
  simpa only [Nat.cast_add,Nat.cast_mul,mul_add,← mul_assoc,hz,zero_mul,add_zero] using he.symm

omit [NeZero u] in
theorem selected_match (t : ℕ) (hu : t*u = D) (ht : t*q = D*D)
    (h : u ∣ q) (hq : q ∣ D*D) (C A : Coefficients k) (p : Picks k)
    (B : ShortMasks k q) (hb : agreesBelow k p h B (projectMasks k hq A))
    (s : Secret k) (e : Edge k → ℤ) :
    projection k p (rescaleRows k t C (extendRows k (shortRows k B s e u))) =
      restrictMasks k p (rescaleMasks k t C A) := by
  funext j i
  change lower k ((t:T) * ((B (p j) i).val : ℕ) + lowOffset k t C (p j) i) =
    lower k ((t:T) * A (p j) i + lowOffset k t C (p j) i)
  rw [← multiply_project k t ht hq (A (p j) i),map_add,map_add,
    scaled_lower k t hu h,scaled_lower k t hu h,hb j i]
  rfl

end Blur

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
