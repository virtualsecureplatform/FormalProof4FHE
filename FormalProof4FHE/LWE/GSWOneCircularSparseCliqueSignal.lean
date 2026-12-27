import FormalProof4FHE.LWE.GSWOneCircularSparseCliqueCenter

/-! # An exact affine expression after changing just the selected pairs -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.SparseClique
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Mini.Remix (atRoot)
open LeftoverHash (binarySubsetSum)
open Extrapolate (score)
open PairBalance (test)
open BinaryAux (compressedView)
open NativePublic (rowMask)
open NativeDiagonal (probe energy)
open DigitSlice (layer avg addAt)
open NativeMeasure (countAt)
open NativeHints (translated)

open NativeHints (upperPart body observeBody internalGap adjust record)
open RowColumn (price row panel bill)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow)
open RowColumn (rate change branch compressed)
open Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (sum_expect abs_mean)
open FreshEntropy (Source of_cap advice reserve error)
open NativeHints (Label as_message restore)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
  (observe blank toZero zero_bound)
open PrecisionGates (twoWidths twoWidths_fits)
open NativeShort (dist dif mem_dif)
open Switch.Slice.Partial.Graph.Owners.Combined.Active (size_eq)
open FreshSphere (order bits flip flip_eq spare)
open FreshSphere renaming radius → halfSize
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
  (Products LinearPart product gadgetBlock signal_product at_level at_public)

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "offer" => ViewObserver k
local notation "pub" => publicSamples k
local notation "testLaw" => NativeHints.translated k

local notation "sig" => StoredParity.signal (native k) (publicSamples k)
local notation "Y" => Affine.Body k
local notation "RingK" => ZMod (modulus k)
local notation "Wg" => TFHE.Gadget.Base.Parameters.levels (native k)

local notation "I" => Fin (dimension k)
local notation "V" => Fin (dimension k) → ZMod (modulus k)

local notation "Rows" => Finset (Fin (dimension k))

local notation "Sgn" => direction (modulus k)
local notation "Cp" => center (modulus k)
local notation "rot" => sign (modulus k)
local notation "Bl" => gadgetBlock k
local notation "offset" => observeBody k

/-- A product change only at pairs of distinct indices. -/
def cross (x : V) : Products k := fun p ↦
  Fin.cases 0 (fun j ↦ if p.1 = j then 0 else x p.1 * x j) p.2

def slope (x : V) : LinearPart k := fun p ↦
  Fin.cases (Pi.single p.1 1) (fun j ↦ if p.1 = j then Pi.single p.1 1
    else Pi.single p.1 (x j) + Pi.single j (x p.1)) p.2

theorem linearize (x : V) (s : Ks) :
    product k s - cross k (binaryEmbed s - x) =
      slope k x *ᵥ binaryEmbed s - cross k x := by
  funext p
  rcases p with ⟨i,j⟩
  simp only [Pi.sub_apply,mulVec]
  cases j using Fin.cases with
  | zero =>
    cases hs : s i <;> simp [product,Worst.PublicRelation.Lifted.factor,
      cross,slope,single_dotProduct,binaryEmbed,hs]
  | succ j =>
    by_cases he : i = j
    · subst j
      cases hs : s i <;> simp [product,Worst.PublicRelation.Lifted.factor,
        cross,slope,single_dotProduct,binaryEmbed,hs]
    simp only [slope,Fin.cases_succ,ite_eq_right he,add_dotProduct,single_dotProduct]
    cases hs : s i <;> cases ht : s j <;>
      simp [product,Worst.PublicRelation.Lifted.factor,cross,he,binaryEmbed,hs,ht] <;> ring

theorem turn (x : V) (p : Bool) :
    cross k (fun i ↦ rot p * x i) = cross k x := by
  funext a
  rcases a with ⟨i,j⟩
  cases j using Fin.cases <;> cases p <;> simp [cross,sign]

theorem same (h : ℕ) (s a : Ks) (U : Rows) (hu : U.card = 2*h) :
    cross k (binaryEmbed s - Cp (encode h s a U)) = cross k (Sgn a U) := by
  rw [← turn k (Sgn a U) (side s a U)]
  apply congrArg (cross k)
  funext i
  rw [Pi.sub_apply,center_eq _ _ _ _ _ hu,sub_sub_cancel]

def shift (a : Ks) (U : Rows) : Y := Bl *ᵥ cross k (Sgn a U)

def translate (x : V) (z : Y) : Obs :=
  (-(Bl * slope k x).transpose,-(Bl *ᵥ cross k x) + z)

theorem identity (h : ℕ) (s a : Ks) (U : Rows) (hu : U.card = 2*h) (z : Y) (D : offer) :
    offset D s (sig s - shift k a U + z) =
      score (testLaw s (translate k (Cp (encode h s a U)) z)) D := by
  rw [shift,← signal_product,← same k h s a U hu,← mulVec_sub,linearize,
    mulVec_sub,translate,← NativeHints.translate_body,vecMul_transpose,mulVec_mulVec]
  rw [sub_eq_add_neg,add_assoc]

theorem fixed_public (a : Ks) (U : Rows) (j : Fin pub) :
    shift k a U (publicColumn (native k) (n := N) (p := pub) j) = 0 :=
  at_public k _ _

theorem fixed_first (a : Ks) (U : Rows) (i : I) (d : Fin Wg) :
    shift k a U (levelRow k (i,0) d) = 0 := by
  rw [shift,at_level]
  simp [cross]

theorem pair (a : Ks) (U : Rows) (i j : I) (d : Fin Wg) :
    shift k a U (levelRow k (i,j.succ) d) =
      if i ≠ j ∧ i ∈ U ∧ j ∈ U then
        -((2:RingK)^d.val) * (rot (a i) * rot (a j)) else 0 := by
  rw [shift,at_level]
  by_cases he : i = j
  · subst j
    simp [cross]
  by_cases hi : i ∈ U <;> by_cases hj : j ∈ U <;>
    simp [cross,direction,he,hi,hj]

end

end FormalProof4FHE.LWE.GSWOneCircular.SparseClique
