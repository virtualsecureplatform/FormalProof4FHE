import FormalProof4FHE.LWE.GSWOneCircularGridPrecisionResidues

/-! # Independent coordinates for the group of response changes -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.GridPrecision

open GSWSelfKey Prediction GSWSampling Security GSWStoredSecurityView
open GSWQuadraticPreimageParameters RecursiveQuadraticParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open Extrapolate (score)
open Tangent.Clique.Direct.Flip.Original (size size_eq)

open NativeHints (observeBody translated)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open FreshLabels (Kernel)
open AffineRelations (group terms IsRelation)
open ClassRank (Directions includeShift Supports Fits Energy gap Secure)
open FreshEntropy (reserve Source)
open NativeHints (address relevant body upperPart penalty erase_lower)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow)
open RelationNoise (coefficient)
open Finsupp (linearCombination)
open UpperClass (fiber phase)
open ParityGrid (Layout through)
open GridMoments (table supportAt layer)
open NativeHints (expose)
open NativeCarry (shift)
open GridMoments (monomial character moment sign mass bit)
open AffineRelations (point)
open ParityGrid (seed encode)
open GridLift (offset high)
open GridMoments (residual)
open NativeHints (baseLevel)

/-! ## Reading all moment residues at the first active level -/

section

variable (k : ℕ)
local notation "Q" => ZMod (modulus k)
local notation "Pos" => Fin (dimension k)
local notation "Dig" => Fin (TFHE.Gadget.Base.Parameters.levels (native k))
variable {t a : ℕ} (ι : Layout (dimension k) t (a+2)) (l : Bits (dimension k))
local notation "Word" => Finset (Fin t)

theorem coordinates (M : Word → ℤ) (i j : Pos) (b : Dig) :
    high k ι l M (levelRow k (i,j.succ) b) =
      if cutoff k ≤ b.val then
        -((2:Q)^(b.val-cutoff k)) * ((sign (l i ^^ l j) : Q) * row k (a+2) M (supportAt ι i j))
      else 0 := by
  rw [GridLift.high_pair]
  split
  next h =>
    rw [GridMoments.table,Int.cast_mul,row]
    have he : (2:Q)^b.val = 2^cutoff k * 2^(b.val-cutoff k) := by
      rw [← pow_add,Nat.add_sub_of_le h]
    rw [he]
    ring
  rfl

theorem reference (M : Word → ℤ) (i j : Pos) :
    high k ι l M (levelRow k (i,j.succ) (baseLevel k)) =
      -((sign (l i ^^ l j) : Q) * row k (a+2) M (supportAt ι i j)) := by
  rw [coordinates,show (baseLevel k).val = cutoff k from rfl,ite_eq_left le_rfl,
    Nat.sub_self,pow_zero,neg_one_mul]

theorem complete (M P : Word → ℤ) :
    high k ι l M = high k ι l P ↔ residues k (a+2) M = residues k (a+2) P := by
  rw [← sums_iff]
  constructor
  · intro h U hu
    obtain ⟨⟨i,j⟩,hs⟩ := GridExposure.split_pair ι U hu
    dsimp at hs
    have he := (reference k ι l M i j).symm.trans
      ((congrFun h (levelRow k (i,j.succ) (baseLevel k))).trans (reference k ι l P i j))
    rw [neg_inj,hs] at he
    have hh : (sign (l i ^^ l j) : Q) * (sign (l i ^^ l j) : Q) = 1 := by
      rw [← Int.cast_mul,GridMoments.twice,Int.cast_one]
    exact (remove_sign hh).mp he
  intro h
  funext c
  refine NativeCarry.each k (P := fun t ↦ high k ι l M t = high k ι l P t) ?_ ?_ c
  · intro u
    simp only [GridLift.high,GridLift.trim,GridLift.at_public]
  rintro ⟨i,j⟩ b
  cases j using Fin.cases with
  | zero => simp only [GridLift.high,GridLift.trim,GridLift.at_linear]
  | succ j => rw [coordinates,coordinates,h _ (GridMoments.card_le ι i j)]

end

/-! ## Independent residue words for the upper response group -/

section

/-- A word has length zero when its coefficient has no effect. -/
abbrev Words (k t r : ℕ) := (T : Finset (Fin t)) → ZMod (2^precision k r T.card)

section

variable (k : ℕ) {t r : ℕ}

def repr (x : Words k t r) : Finset (Fin t) → ℤ := fun T ↦ (x T).val

theorem canonical (x : Words k t r) : residues k r (repr k x) = x := by
  funext T
  unfold residues repr
  rw [Int.cast_natCast,ZMod.natCast_zmod_val]

theorem sum_value (u v : Finset (Fin t) → ℤ) :
    residues k r (u+v) = residues k r u + residues k r v := by
  funext T
  simp [residues]

end

section

variable (k : ℕ)
variable {t a : ℕ} (ι : Layout (dimension k) t (a+2)) (l : Bits (dimension k))
local notation "Word" => Finset (Fin t)

local notation "W" => Words k t (a+2)
local notation "Dir" => Directions k (phase k) (fiber k ι l)

noncomputable def draw (x : W) : Dir :=
  ⟨high k ι l (repr k x),(GridLift.restricted k ι l).mpr ⟨_,rfl⟩⟩

theorem draw_residues (M : Word → ℤ) :
    (draw k ι l (residues k (a+2) M)).val = high k ι l M :=
  (complete k ι l _ _).mpr (canonical k _)

theorem bijective : Function.Bijective (draw k ι l) := by
  constructor
  · intro x y h
    have he := (complete k ι l (repr k x) (repr k y)).mp (congrArg Subtype.val h)
    rw [canonical,canonical] at he
    exact he
  intro v
  obtain ⟨M,he⟩ := (GridLift.restricted k ι l).mp v.property
  exact ⟨residues k (a+2) M,Subtype.ext ((draw_residues k ι l M).trans he.symm)⟩

theorem additive (x y : W) : draw k ι l (x+y) = draw k ι l x + draw k ι l y := by
  apply Subtype.ext
  change high k ι l (repr k (x+y)) = high k ι l (repr k x) + high k ι l (repr k y)
  rw [← GridLift.high_add,complete,sum_value,canonical,canonical,canonical]

noncomputable def parameters : W ≃+ Dir :=
  { Equiv.ofBijective _ (bijective k ι l) with map_add' := additive k ι l }

end

end

end FormalProof4FHE.LWE.GSWOneCircular.GridPrecision
