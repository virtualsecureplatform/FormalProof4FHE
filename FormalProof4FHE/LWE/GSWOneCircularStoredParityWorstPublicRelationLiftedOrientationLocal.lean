import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedOrientationGame

/-! # Reduction of the full self-key game to one local mixed difference -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.Orientation
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine.Rigidity.Public.Rows.Projection (depth)
open Correction.Affine (Secret)
open Sum (inl inr)
variable (k : ℕ)
local notation "N" => dimension k
local notation "d" => depth k
local notation "w" => scale k ^ 3
local notation "H" => depth k * scale k ^ 3
local notation "Z" => Bits (H)
local notation "A" => Bits (depth k)
local notation "B" => Bits (H - depth k)

variable (D : ViewObserver k)

local notation "g" => native k
local notation "p" => publicSamples k

noncomputable def contribution (z : Z) (b : B) :=
  if ready k z then (∑ i, edge (tableAt k D z b) i) / 4 else 0

theorem contribution_eq (z : Z) (b : B) :
    contribution k D z b = diagonal k D z b - redraw k D z b := by
  by_cases h : ready k z
  · simp only [contribution,redraw,endpoint,ite_eq_left h,diagonal,← telescope]
    rw [Finset.expect_comm (f := fun c a ↦ tableAt k D z b a c)]
  simp only [contribution,redraw,endpoint,ite_eq_right h,
    Finset.expect_const Finset.univ_nonempty,sub_self]

noncomputable def localGap := |𝔼 z, 𝔼 b, contribution k D z b|

theorem localGap_eq : localGap k D =
    |accepted k D id - 𝔼 z, 𝔼 b, redraw k D z b| := by
  simp only [localGap,contribution_eq,Finset.expect_sub_distrib,diagonal_eq]

theorem approximation :
    |advantage g N p (fresh k) D - localGap k D| ≤ redrawError k D := by
  rw [← original,toZero,localGap_eq,redrawError]
  refine le_trans (abs_abs_sub_abs_le_abs_sub _ _) ?_
  rw [sub_sub_sub_cancel_left]

theorem circular_iff_local (hl : Hard depth) :
    Circular ↔ ∀ (P : Polynomial ℕ) (O : ∀ j, ViewObserver j),
      Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Small O P →
      negligible (fun j ↦ ENNReal.ofReal (localGap j (O j))) := by
  constructor
  · intro h P O ho
    refine negligible_of_le ?_ (negligible_ofReal_add (h P O ho) (secure hl P O ho))
    intro j
    apply ENNReal.ofReal_le_ofReal
    linarith only [(abs_le.mp (approximation j (O j))).1]
  intro h P O ho
  refine negligible_of_le ?_ (negligible_ofReal_add (h P O ho) (secure hl P O ho))
  intro j
  apply ENNReal.ofReal_le_ofReal
  linarith only [(abs_le.mp (approximation j (O j))).2]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.Orientation
