import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutJointBinary

/-! # Reindexing public offsets with a single projection guess -/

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




namespace Geometric

open Quarter (clique)
local notation "Rows" => ShortRows k D
local notation "w₀" => (width k - cutoff k)
local notation "Vertices" => Finset (Fin N)
local notation "Edges" => Finset (Edge k)

namespace Rectangle

open Blur.Binary.Paired
local notation "Index" => Fin N × Fin N
local notation "Random" => Coin w₀
local notation "Tape" => (Index) → Random
local notation "Offset" => Edge k → Z
local notation "Mask" => Fin N → Z

local notation "Cells" => Finset (Index)
local notation "MatrixZ" => (Index) → Z

namespace Joint

variable {ι β : Type} [AddCommGroup β]
variable (P : Pattern k ι β) (v c : Edge k → ZMod (radixSize k)) (q₀ : ZMod (radixSize k))
variable (w : Fin (dimension k) → ι) (U : β → ZMod (radixSize k))

def translate (z : Z) : Offset := fun j ↦ c j + z * v j

def amount (a : Bool) : Z := if a then 0 else P.step

def plan (r : β × Z) (H : ShortMasks k D) (a : Bool) : Rows :=
  fun j ↦ (H j + (motion k P v w r).1 j,
    translate k v c (amount k P a + q₀ * r.2 + U r.1) j)

def reroll (z : β → Z) (t : Z) : Equiv.Perm (β × Z) where
  toFun r := (r.1,t+r.2-z r.1)
  invFun r := (r.1,r.2+z r.1-t)
  left_inv := by rintro ⟨x,y⟩; simp
  right_inv := by rintro ⟨x,y⟩; simp

theorem inner (s : Secret k) (r : β × Z) (j : Edge k) :
    dotProduct (binaryEmbed s) ((motion k P v w r).1 j) = projection k P w s r.1 * v j := by
  simp only [dotProduct,motion,AddMonoidHom.coe_mk,ZeroHom.coe_mk,projection,
    Finset.sum_mul,mul_assoc]

theorem effect (s : Secret k) (z : β → Z)
    (hz : ∀ a, U a = projection k P w s a + q₀*z a)
    (H : ShortMasks k D) (a b : Bool)
    (hh : ∀ j, dotProduct (binaryEmbed s) (H j) =
      (amount k P a - amount k P b)*v j)
    (r : β × Z) (t : Z) (j : Edge k) :
    let Y := plan k P v c q₀ w U (reroll k z t r) H a
    (Y j).2 - dotProduct (binaryEmbed s) (Y j).1 =
      translate k v c (amount k P b + q₀*(t+r.2)) j := by
  simp only [plan,dotProduct_add,hh,inner,translate,reroll,Equiv.coe_fn_mk,hz]
  ring

end Joint
end Rectangle
end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
