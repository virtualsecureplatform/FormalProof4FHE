import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountRadixNoise

/-! # Dyadic noise for the reduced key -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent Tangent.Clique.Direct.Reorder.Block.Fixed
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Restriction
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public.Rows.Projection (depth)
open Fragile (grid prime removed pairs mass altered)
open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)

variable (k : ℕ) (f : Guess k)
local notation "N" => dimension k
local notation "M" => count k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "key" => fixedRealView (p := publicSamples k) (native k) (fresh k)
variable (s : Secret k)

open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)

local notation "R" => ZMod (modulus k)
local notation "W" => GSWOneCircular.weight k
local notation "L" => GSWOneCircular.cutoff k


local notation "D" => radixSize k
local notation "S" => ZMod (radixSize k)
local notation "gwt" => GSWMixedStoredView.weight (native k) N (publicSamples k)
local notation "gshape" => shape (native k) N (publicSamples k)
open GSWBinaryRandomization (monomialValue)

local notation "φ" => GSWBinaryRandomization.signal gshape gwt (binaryEmbed s)
local notation "A₀" => Matrix (Fin N) (Fin M) S
local notation "b₀" => Fin M → S

local notation "I" => Option (Fin N)
local notation "E" => ProbComp.sampleIID M (fresh k)

local notation "SmallBatch" => BatchTranscript S N M

local notation "w" => (width k - L)
local notation "read" => unpack (native k) (publicSamples k)

open Correction.Affine.Rigidity.Public.Rows (rows index Coords available)
open Correction.Affine.Rigidity.Public.Rows.Projection
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open IntervalCover.Circuit.Gates.Elimination
open LeftoverHash
local notation "r" => rows k
local notation "d₀" => depth k


local notation "V₀" => (Fin d₀ → S)
local notation "B₀" => Matrix (Fin N) (Fin d₀) S

open Correction.Affine.Rigidity.Public.Rows (narrowBox collisions count_bound enough Close)
open TFHE.NoiseBounds
local notation "Rad" => radius k

variable (g : RadixGuess k)

local notation "J" => (2 * radius k)
local notation "Z" => ZMod (2 * radius k)
local notation "U" => (Fin M → Z)
local notation "V" => (Fin M → Fin W)
local notation "wide" => wideRadius k
local notation "idealNoise" => ProbComp.sampleIID M (UniformInterval.draw (modulus k) wide)
local notation "cost₀" => GSWOneCircular.overhead M k

attribute [local instance] unit_modulus
open Correction.Affine.Rigidity.Public (swap)


variable (i : Fin (dimension k)) (z : Fin (count k) → ZMod (2 * radius k))

def lowBody (b : b₀) : U := fun j ↦ ↑(b j).val
def liftBody : b₀ := fun j ↦ ↑(z j).val

def offsetIndex (b : b₀) : U := fun j ↦ ↑Rad - lowBody k b j
def gridBody (b : b₀) : b₀ := b + dyadicError k (offsetIndex k b)

def roundedKey (A : A₀) : SmallBatch := (A,gridBody k (phaseLow k s A))

def dither (X : SmallBatch) : SmallBatch :=
  (X.1 + Sketch.patch i (liftBody k z), X.2 + liftBody k z)

def undither (X : SmallBatch) : SmallBatch :=
  (X.1 - Sketch.patch i (liftBody k (lowBody k X.2)), X.2 - liftBody k (lowBody k X.2))

theorem radix_multiple (hk : 1 ≤ k) : J ∣ D := by
  rw [radix_size k hk,radius,← pow_succ']
  exact pow_dvd_pow _ (by unfold scale; omega)

theorem lowBody_cast (hk : 1 ≤ k) (b : b₀) (j : Fin M) :
    lowBody k b j = ZMod.castHom (radix_multiple k hk) Z (b j) :=
  (map_natCast (ZMod.castHom (radix_multiple k hk) Z) (b j).val).symm.trans
    (congrArg (ZMod.castHom (radix_multiple k hk) Z) (ZMod.natCast_zmod_val _))

theorem grid_zero (hk : 1 ≤ k) (b : b₀) :
    lowBody k (gridBody k b) = 0 := by
  funext j
  simp only [lowBody_cast k hk,gridBody,dyadicError,offsetIndex,Pi.add_apply,Pi.zero_apply,
    map_add,map_sub,map_natCast,ZMod.natCast_zmod_val]
  abel

theorem undither_eq (hk : 1 ≤ k) (A : A₀) :
    undither k i (dither k i z (roundedKey k s A)) = roundedKey k s A := by
  have he (b : b₀) : lowBody k (gridBody k b + liftBody k z) = z := by
    funext j
    rw [lowBody_cast k hk,Pi.add_apply,map_add,← lowBody_cast k hk,grid_zero k hk,
      Pi.zero_apply,zero_add,liftBody,map_natCast,ZMod.natCast_zmod_val]
  simp only [undither,dither,roundedKey,he,add_sub_cancel_right]

theorem phase_patch (hi : s i = true) (A : A₀) :
    phaseLow k s (A + Sketch.patch i (liftBody k z)) = phaseLow k s A + liftBody k z := by
  have he := Sketch.translate (AddMonoidHom.id (Fin M → S)) (reducedSignal k)
    A s i (liftBody k z)
  rw [ite_eq_left hi] at he
  exact he

theorem dither_eq (hk : 1 ≤ k) (hi : s i = true) (A : A₀) :
    dither k i z (roundedKey k s A) =
      (A + Sketch.patch i (liftBody k z),phaseLow k s (A + Sketch.patch i (liftBody k z)) +
        dyadicError k (offsetIndex k (phaseLow k s (A + Sketch.patch i (liftBody k z))) + z)) := by
  rw [phase_patch k s i z hi]
  have he (b : b₀) : offsetIndex k (b + liftBody k z) + z = offsetIndex k b := by
    funext j
    simp only [Pi.add_apply,offsetIndex,lowBody_cast k hk,liftBody,map_add,map_natCast,
      ZMod.natCast_zmod_val]
    abel
  rw [he]
  exact Prod.ext rfl (add_right_comm _ _ _)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
