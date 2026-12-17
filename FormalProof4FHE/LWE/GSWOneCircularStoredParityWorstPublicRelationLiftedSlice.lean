import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedCoupling
import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstFragileRandom

/-! # Conditional test on an arbitrary slice of the key and message distribution -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine.Rigidity.Public.Rows.Projection
open LeftoverHash LatticeCrypto
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public.Rows (Mask narrowBox)
open TFHE.NoiseBounds
open scoped Classical
variable (k : ℕ)

local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "pub" => publicSamples k
local notation "Rad" => wideRadius k
local notation "row" => publicColumn (native k) (n := N) (p := pub)
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "V" => Fin N → R

open Sum (inl inr)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic (Has BatchSize)
open IntervalCover.Circuit.Gates.Validation (residue residueCost)
open GSWQuadraticPreimageGSW
local notation "W" => width k
local notation "sig" => StoredParity.signal (native k) pub
local notation "col" => Fin.natAdd (publicSamples k)

open Tangent Tangent.Clique.Direct.Reorder.Block.Fixed
open Restriction
open Worst.Fragile (prefixTest prefixResponse prefix_menu)
local notation "freshKey" => fixedRealView (p := pub) (native k) (fresh k)
local notation "g" => native k
variable {r : ℕ → ℕ} (e : LayoutAt r k)
local notation "Ext" => Masks (modulus k) (N - r k) M
local notation "L" => HalfAt r k
local notation "U" => Bits (r k)
local notation "Y" => Bits (N - r k)
local notation "merge" => Restriction.join e Bool
local notation "phaseAt" => Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.phase g pub


noncomputable def checked (f : Guess k) (s t : Secret k) :=
  Extrapolate.score (freshKey s) (fun X ↦ prefixTest k f (save (replaceMessage k s t X)))

def outer (B : Ext) : Batch k := (masks e (0,B),0)

def effect (B : Ext) (a : U) (b : Y) (t : Secret k) : Body k :=
  binaryEmbed b ᵥ* B + gadgetBlock k *ᵥ message k t (merge (a,b))

noncomputable def observe (D : ViewObserver k) (s t : Secret k) :=
  Extrapolate.score (freshKey s) (fun X ↦ D (save (replaceMessage k s t X)))

noncomputable def base (D : ViewObserver k) (B : Ext) (a : U) :=
  Extrapolate.score (Twin.fixed (fresh k) M a) (onHalf g pub D e (outer k e B))

set_option maxHeartbeats 800000 in
theorem observe_law (D : ViewObserver k) (a : U) (b : Y) (t : Secret k) :
    observe k D (merge (a,b)) t = 𝔼 B : Ext,
      (diff k D e (outer k e B) (0,effect k e B a b t) a + base k e D B a) := by
  simp only [observe,diff,sensitivity,base,sub_add_cancel,Extrapolate.score]
  rw [← StoredParity.average]
  apply congrArg ENNReal.toReal
  apply probOutput_congr rfl
  simp only [fixedRealView,GSWBinaryRandomization.realView,Twin.fixed,bind_assoc,pure_bind]
  conv_lhs => rw [← split_draw (masks (q := modulus k) (m := M) e),evalDist_bind_bind_swap]
  refine evalDist_bind_congr' _ fun B ↦ ?_
  refine evalDist_bind_congr' _ fun A ↦ ?_
  refine evalDist_bind_congr' _ fun u ↦ ?_
  simp only [onHalf,Tangent.Clique.Direct.Reorder.Block.Fixed.shifted,← add_assoc,← pad_sum]
  unfold liftObserver
  apply congrArg evalDist
  apply congrArg D
  apply congrArg (storeTranscript g)
  unfold outer
  rw [← pad_add]
  apply Prod.ext
  · exact congrArg (fun C ↦ masks e (C,B)) (add_zero A).symm
  change binaryEmbed (merge (a,b)) ᵥ* masks e (A,B) + sig (merge (a,b)) + u -
      sig (merge (a,b)) + gadgetBlock k *ᵥ message k t (merge (a,b)) =
    binaryEmbed a ᵥ* A + u + effect k e B a b t + 0
  rw [joined,effect]
  abel

theorem slice_law (f : Guess k) (a : U) (b : Y) (t : Secret k) :
    checked k f (merge (a,b)) t =
      𝔼 B : Ext, prefixResponse k f e (outer k e B) (0,effect k e B a b t) a := by
  have h := observe_law k e (prefixTest k f) a b t
  simp only [diff,sensitivity,base,sub_add_cancel] at h
  exact h

theorem prefix_normal (f : Guess k) (z : Batch k) (t : L) (a : U) :
    prefixResponse k f e z t a = prefixResponse k f e z (0,phaseAt t a) a := by
  have h := Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.normalize
    g pub (prefixTest k f) e (fresh k) z t a
  unfold sensitivity at h
  unfold prefixResponse
  linarith only [h]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
