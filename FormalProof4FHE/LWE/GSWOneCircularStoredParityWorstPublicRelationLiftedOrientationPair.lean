import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedOrientationConjugate
import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedGame

/-! # A single fixed exchange of the first two control ciphertexts -/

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

open GSWMixedStoredView Tangent
local notation "pp" => publicSamples k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "g" => native k
local notation "save" => storeTranscript (native k) (n := N) (p := pp)
local notation "C" => GSWQuadraticPreimageGSW.columns (native k) N
local notation "L" => TFHE.Gadget.Base.Parameters.levels (native k)

open Tangent.Clique.Direct.Reorder (template orbit_bound)
open Tangent.Clique.Direct.Reorder.Swap (path)
open Tangent.Clique.Direct.Complement (mark zero_score real_score)
local notation "Perm" => Equiv.Perm (Fin (dimension k))
variable (D : ViewObserver k)

open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)
open Tangent.Clique.Direct.Flip.Original (size_eq)

theorem original_order :
    advantage g N pp (fresh k) D =
      |ordered k D 1 - Extrapolate.score (zero g N pp (fresh k)) D| := by
  rw [← original]
  rfl

theorem pair_bound : pairGap k D ≤ advantage g N pp (fresh k) D +
    advantage g N pp (fresh k) (D ∘ rewire k 1 (exchange k)) := by
  rw [pairGap,original_order,original_order,order_action,zero_action,inv_one,one_mul,one_mul,
    abs_sub_comm (ordered k D (exchange k))]
  exact abs_sub_le _ _ _

theorem reduction (P : Polynomial ℕ) (hd : Within P k D) :
    ∃ O : ViewObserver k, Within P k O ∧
      advantage g N pp (fresh k) D ≤ (N : ℝ) * pairGap k O + shuffleError k D := by
  obtain ⟨u,_,hu⟩ := Finset.exists_max_image Finset.univ
    (fun v : Perm × Perm ↦ pairGap k (D ∘ rewire k v.1 v.2)) Finset.univ_nonempty
  let O := D ∘ rewire k u.1 u.2
  refine ⟨O,within_action k D _ _ P hd,?_⟩
  rw [original_order]
  refine (abs_sub_le _ (shuffled k D) _).trans (add_le_add ?_ (le_refl (shuffleError k D)))
  unfold shuffled
  rw [← Finset.expect_const (Finset.univ_nonempty (α := Perm)) (ordered k D 1),
    ← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty ?_)
  intro σ _
  rw [← Tangent.Clique.Direct.Reorder.Swap.telescope]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hh (i : Fin N) : |ordered k D (Equiv.swap i (path σ i.val i) * path σ i.val) -
      ordered k D (path σ i.val)| ≤ pairGap k O := by
    obtain ⟨π,ρ,h⟩ := step_bound k D i (path σ i.val i) (path σ i.val)
    exact h.trans (hu (π,ρ) (Finset.mem_univ _))
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hh i)

def PairSecure : Prop :=
  ∀ (P : Polynomial ℕ) (O : ∀ j, ViewObserver j),
    Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Small O P →
    negligible (fun j ↦ ENNReal.ofReal (pairGap j (O j)))

theorem pair_of_circular (h : Circular) : PairSecure := by
  intro P O ho
  exact negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (pair_bound j (O j)))
    (negligible_ofReal_add (h P O ho)
      (h P (fun j ↦ O j ∘ rewire j 1 (exchange j))
        (fun j ↦ within_action j _ _ _ P (ho j))))

theorem circular_iff_pair (hl : Hard dimension) : Circular ↔ PairSecure := by
  refine ⟨pair_of_circular,?_⟩
  intro h P O ho
  choose T ht hu using fun j ↦ reduction j (O j) P (ho j)
  refine negligible_of_le ?_ (negligible_ofReal_add
    (scaled Tangent.Clique.Direct.Flip.Original.size (h P T ht)) (native_shuffle hl P O ho))
  intro j
  apply ENNReal.ofReal_le_ofReal
  rw [size_eq]
  exact hu j

theorem pair_failure_iff_matrix (hl : Hard dimension) :
    ¬PairSecure ↔ ∃ (Q : Polynomial ℕ) (G : ∀ j, Lifted.Algorithm j),
      (∀ j, Lifted.FitsAll j (G j) (Q.eval j)) ∧
      ¬negligible (fun j ↦ ENNReal.ofReal (Lifted.success j (G j))) := by
  rw [← circular_iff_pair hl]
  exact Lifted.failure_iff_matrix hl

theorem stored_exchange : pairGap k D =
    |Extrapolate.score (real g N pp (fresh k)) D -
      Extrapolate.score (real g N pp (fresh k))
        (D ∘ Tangent.Clique.Direct.Reorder.permute g pp (exchange k))| := by
  rw [pairGap,real_score,real_score]
  apply congrArg abs
  apply congrArg (fun x : ℝ ↦ ordered k D 1 - x)
  unfold ordered accepted
  apply Finset.expect_congr rfl
  intro s _
  exact congrArg ENNReal.toReal (probOutput_congr rfl
    (Tangent.Clique.Direct.Reorder.law (fresh k) g pp (exchange k) D s).symm)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.Orientation
