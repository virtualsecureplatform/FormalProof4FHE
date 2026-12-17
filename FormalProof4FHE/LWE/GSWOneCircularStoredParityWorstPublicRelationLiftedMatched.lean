import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedMixed

/-! # A concrete comparison preserving Hamming weight and disjoint pair parities -/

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

open Tangent.Clique.Direct.Flip.Original (size size_eq)
local notation "d" => depth k

theorem fits_pairs : 2*d ≤ N := by
  have hn : N = 2 * scale k ^ 5 := by
    simp [dimension,RecursiveFeatureBootstrapParameters.dimension,
      RecursiveFeaturePublicKeyParameters.dimension,binaryDimension]
  rw [hn]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by unfold scale; omega) (by decide : 2 ≤ 5))

def pivots : LayoutAt depth k :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le (show d ≤ N by have := fits_pairs k; omega)))

def partner : Links (r := depth) k := fun i ↦
  if h : i.val < d then some ⟨i.val,h⟩ else none

def population (s : Secret k) := (Finset.univ.filter fun i ↦ s i = true).card

noncomputable def weightTag (s : Secret k) : Fin ((Tangent.Clique.Direct.Flip.Original.size + 1).eval k) :=
  ⟨population k s,by
    rw [Polynomial.eval_add,Polynomial.eval_one,size_eq]
    exact Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp))⟩

noncomputable def profile := summary k (pivots k) (partner k) (weightTag k)

def leftIndex (i : Fin d) := pivots k (inl i)
def rightIndex (i : Fin d) := pivots k (inr (Fin.castLE (show d ≤ N-d by have := fits_pairs k; omega) i))

theorem profile_iff (s t : Secret k) :
    profile k s = profile k t ↔
      population k s = population k t ∧
      (∀ i : Fin d, (s (leftIndex k i) ^^ s (rightIndex k i)) =
        (t (leftIndex k i) ^^ t (rightIndex k i))) ∧
      ∀ j : Fin (N-d), d ≤ j.val → s (pivots k (inr j)) = t (pivots k (inr j)) := by
  change (labelOf k (pivots k) (partner k) s,weightTag k s) =
    (labelOf k (pivots k) (partner k) t,weightTag k t) ↔ _
  rw [Prod.mk.injEq,Fin.ext_iff,and_comm]
  refine and_congr Iff.rfl ?_
  have he (v : Secret k) (j : Fin (N-d)) :
      labelOf k (pivots k) (partner k) v j =
        if h : j.val < d then v (leftIndex k ⟨j.val,h⟩) ^^ v (pivots k (inr j))
        else v (pivots k (inr j)) := by
    by_cases hj : j.val < d
    · simp [labelOf,changeBits,partner,hj,Restriction.join,leftIndex,Bool.xor_comm]
    simp [labelOf,changeBits,partner,hj,Restriction.join]
  constructor
  · intro h
    constructor
    · intro i
      have h' := congrFun h (Fin.castLE (show d ≤ N-d by have := fits_pairs k; omega) i)
      simpa only [he,Fin.val_castLE,dite_eq_left i.isLt,rightIndex] using h'
    intro j hj
    simpa only [he,dite_eq_right (not_lt.mpr hj)] using congrFun h j
  rintro ⟨hp,hx⟩
  funext j
  rw [he,he]
  split
  next h => exact hp ⟨j.val,h⟩
  next h => exact hx j (le_of_not_gt h)

theorem matched_secure (hl : Hard depth) (B : Polynomial ℕ) (O : ∀ j, ViewObserver j)
    (ho : Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Small O B) :
    negligible (fun j ↦ ENNReal.ofReal (redrawGap j (profile j) (O j))) :=
  redraw_secure hl B (Tangent.Clique.Direct.Flip.Original.size+1) O ho pivots partner weightTag

theorem circular_iff_matched (hl : Hard depth) :
    Circular ↔ ∀ (B : Polynomial ℕ) (O : ∀ j, ViewObserver j),
      Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Small O B →
      negligible (fun j ↦ ENNReal.ofReal (mixed j (profile j) (O j))) :=
  circular_iff_mixed hl (Tangent.Clique.Direct.Flip.Original.size+1) pivots partner weightTag

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
