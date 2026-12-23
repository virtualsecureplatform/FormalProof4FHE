import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedGame
import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedUnique
import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationErrorBits
import FormalProof4FHE.LWE.GSWOneCircularStoredParityHighDigits

/-! # Reading the secret from the lowest bit of each mask coefficient -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic (Has)
open PublicRelation.ErrorBits (parity parity_val)
open Correction.Affine (Secret Body)
open Correction.Affine.Digits (active shift payoff rate endpoint)
open Sum (inl inr)
variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "W" => width k
local notation "freshKey" => fixedRealView (p := pub) (native k) (fresh k)

def bitsOf (v : Vec k) : Secret k :=
  fun i ↦ decide ((parity k (v (inr (inl i)))).val = 1)

theorem word_bit (x : R) :
    decide ((parity k x).val = 1) = (word W x).getLsbD 0 := by
  have hw : 0 < W := by unfold width scale; positivity
  rw [parity_val,word,BitVec.getLsbD_ofNat]
  simp [hw,Nat.testBit_zero]

theorem exact_bits (s : Secret k) (X : Batch k) (v : Vec k)
    (hu : uniqueSigns k s X) (hv : validVec k (table k X) v) :
    bitsOf k v = s := by
  funext i
  rcases (hu v).mp hv with rfl|rfl <;>
    cases hs : s i <;> simp [bitsOf,solution,binaryEmbed,hs,ZMod.neg_eq_self_mod_two] <;> decide

def reader (G : Algorithm k) : Guess k := fun v ↦ bitsOf k (G (encode k v))

theorem small (G : Algorithm k) {b : ℕ} (hg : FitsAll k G b) (i : Fin N) :
    Builds (Circuit.wires k) {fun v ↦ reader k G v i} b := by
  have hh : Has (Circuit.wires k) W (fun v ↦ G (encode k v) (inr (inl i))) b :=
    (small_unsigned k G hg).2 i
  have hw : 0 < W := by unfold width scale; positivity
  simp only [reader,bitsOf,word_bit]
  rw [← Nat.add_zero b]
  refine Builds.series hh (.wires ?_)
  exact Set.singleton_subset_iff.mpr ⟨⟨0,hw⟩,rfl⟩

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse
