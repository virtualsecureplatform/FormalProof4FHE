import FormalProof4FHE.LWE.GSWOneCircularUniversalShuffleSecurity

/-! # Low residues determine both shuffled error estimates -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.SeedTransform
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction hiding fixed
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open IntervalCover (noise radiusAt)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open StoredParity.Circuit.Correction.Worst.Padding
open FormalProof4FHE.BlockBinary

open Recycle (rows)
open NativeTriangle (down)
open FreeSet (aux)

open SeedEnvelope (original blank)

open TriangleShuffle (shuffle masks cut)

open UniversalShuffle (maskError idealError)
open NativeTriangle (low_apply)
open SignedError (act)

section

open IntervalCover (noise radiusAt)
open FreeSet (aux)

variable (k : ℕ)
local notation "b" => width (FreeSet.index k) - width (FreeSet.index k) / 3
local notation "v" => 2^(width (FreeSet.index k)/3)
local notation "Ks" => Bits (aux k)
local notation "As" => Restriction.Masks (modulus (FreeSet.index k)) (aux k) (Nat.choose (aux k) 2)
local notation "Tr" => IntervalTriangle.Table k
local notation "p" => modulus (FreeSet.index k)
local notation "reduce₀" => NativeTriangle.low (IntervalTriangle.small_split k)

def Same (A D : As) := ∀ i j, reduce₀ (A i j) = reduce₀ (D i j)

def Both (X Z : Tr) := Same k X.1 Z.1 ∧ ∀ j, reduce₀ (X.2 j) = reduce₀ (Z.2 j)

theorem act_eq {x y : ZMod p} (h : reduce₀ x = reduce₀ y) (r : Bool) :
    reduce₀ (act r x) = reduce₀ (act r y) := by
  cases r <;> simp [act,h]

theorem masks_same {A D : As} (h : Same k A D) (r : Ks) :
    Same k (masks b r A) (masks b r D) := by
  intro i j
  change reduce₀ (act (cut r j) (act (r i) (A i j)) + _) =
    reduce₀ (act (cut r j) (act (r i) (D i j)) + _)
  rw [map_add,map_add,act_eq k (act_eq k (h i j) (r i)) (cut r j)]

theorem shuffle_same {X Z : Tr} (h : Both k X Z) (r : Ks) :
    Both k (shuffle b r X) (shuffle b r Z) := by
  refine ⟨masks_same k h.1 r,fun j ↦ ?_⟩
  have he : reduce₀ ((binaryEmbed r ᵥ* X.1) j) = reduce₀ ((binaryEmbed r ᵥ* Z.1) j) := by
    simp only [vecMul,dotProduct,map_sum,map_mul]
    exact Finset.sum_congr rfl fun i _ ↦ congrArg (_ * ·) (h.1 i j)
  have hu : reduce₀ (X.2 j - (binaryEmbed r ᵥ* X.1) j) =
      reduce₀ (Z.2 j - (binaryEmbed r ᵥ* Z.1) j) := by rw [map_sub,map_sub,h.2,he]
  change reduce₀ (act (cut r j) (X.2 j - (binaryEmbed r ᵥ* X.1) j) + _) =
    reduce₀ (act (cut r j) (Z.2 j - (binaryEmbed r ᵥ* Z.1) j) + _)
  rw [map_add,map_add,act_eq k hu (cut r j)]

theorem blank_same {X Z : Tr} (h : Both k X Z) : blank k X = blank k Z := by
  have he : down v X = down v Z := by
    apply Prod.ext
    · exact Matrix.ext fun i j ↦ (low_apply (IntervalTriangle.small_split k) _).symm.trans
        ((h.1 i j).trans (low_apply (IntervalTriangle.small_split k) _))
    exact funext fun j ↦ (low_apply (IntervalTriangle.small_split k) _).symm.trans
      ((h.2 j).trans (low_apply (IntervalTriangle.small_split k) _))
  rw [blank,blank,SeedEnvelope.joint,SeedEnvelope.joint,he]

theorem original_same {A D : As} (h : Same k A D) : original k A = original k D := by
  have he : SeedEnvelope.sift v (rows.symm A) = SeedEnvelope.sift v (rows.symm D) := by
    funext j i
    exact (low_apply (IntervalTriangle.small_split k) _).symm.trans
      ((h i j).trans (low_apply (IntervalTriangle.small_split k) _))
  rw [original,original,SeedEnvelope.masks,SeedEnvelope.masks,he]

theorem mask_price {A D : As} (h : Same k A D) : maskError k A = maskError k D :=
  Finset.expect_congr rfl fun r _ ↦ original_same k (masks_same k h r)

theorem joint_price {X Z : Tr} (h : Both k X Z) : idealError k X = idealError k Z :=
  Finset.expect_congr rfl fun r _ ↦ blank_same k (shuffle_same k h r)

end

end FormalProof4FHE.LWE.GSWOneCircular.SeedTransform
