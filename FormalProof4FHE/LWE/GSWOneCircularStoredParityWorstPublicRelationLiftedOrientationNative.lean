import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedOrientationCovariance
import FormalProof4FHE.LWE.GSWOneCircularReorderPath

/-! # At native dimension the average over all control permutations is secure -/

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

noncomputable def ordered (σ : Perm) := accepted k D (fun s ↦ s ∘ σ)
noncomputable def shuffled := 𝔼 σ, ordered k D σ
noncomputable def shuffleError :=
  |shuffled k D - Extrapolate.score (zero g N pp (fresh k)) D|

theorem shuffle_bound :
    shuffleError k D ≤ ((N : ℝ)+1) *
      (𝔼 j : Fin (N+1), 𝔼 σ : Perm, discrepancy k D (fun _ ↦ template j ∘ σ)) := by
  have ha (σ : Perm) : ordered k D σ = 𝔼 s, observe k D s (s ∘ σ) := by
    simp only [ordered,accepted,observe_mark]
  have hz : Extrapolate.score (zero g N pp (fresh k)) D =
      𝔼 s, observe k D s (blank k) := by
    simp only [zero_score,observe_blank]
  simp_rw [shuffleError,shuffled,ha,hz]
  rw [Finset.expect_comm,← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans ?_
  have h (s : Secret k) : |(𝔼 σ : Perm, observe k D s (s ∘ σ)) - observe k D s (blank k)| ≤
      ((N : ℝ)+1) * 𝔼 j : Fin (N+1), 𝔼 σ : Perm, difference k D s (template j ∘ σ) := by
    rw [← Finset.expect_const (Finset.univ_nonempty (α := Perm)) (observe k D s (blank k)),
      ← Finset.expect_sub_distrib]
    exact (Finset.abs_expect_le _ _).trans (orbit_bound s (difference k D s) (fun _ ↦ abs_nonneg _))
  refine le_trans (Finset.expect_le_expect fun s _ ↦ h s) ?_
  rw [← Finset.mul_expect,Finset.expect_comm]
  exact le_of_eq (congrArg (fun z : ℝ ↦ ((N:ℝ)+1) * z)
    (Finset.expect_congr rfl fun _ _ ↦ Finset.expect_comm _ _ _))

theorem fixed_secure (hl : Hard dimension) (P : Polynomial ℕ) :
    ∃ δ : ℕ → ℝ, negligible (fun j ↦ ENNReal.ofReal (δ j)) ∧
      ∀ j (O : ViewObserver j), Within P j O → ∀ t, discrepancy j O (fun _ ↦ t) ≤ δ j := by
  obtain ⟨δ,hδ,hu⟩ := decision_uniform hl P 1
  refine ⟨δ,hδ,?_⟩
  intro j O hO t
  let E : LayoutAt dimension j := finSumFinEquiv.trans (finCongr (by omega))
  let J : Links (r := dimension) j := fun _ ↦ none
  exact hu j O hO E _ (parity_partition j E J
    ⟨fun _ _ ↦ t,fun _ ↦ ⟨0,by simp⟩,fun _ ↦ rfl⟩)

open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)
open Tangent.Clique.Direct.Flip.Original (size_eq)

theorem native_shuffle (hl : Hard dimension) (P : Polynomial ℕ) (O : ∀ j, ViewObserver j)
    (ho : Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Small O P) :
    negligible (fun j ↦ ENNReal.ofReal (shuffleError j (O j))) := by
  obtain ⟨δ,hδ,hu⟩ := fixed_secure hl P
  refine negligible_of_le ?_ (scaled (Tangent.Clique.Direct.Flip.Original.size+1) hδ)
  intro j
  apply ENNReal.ofReal_le_ofReal
  rw [Polynomial.eval_add,Polynomial.eval_one,size_eq,Nat.cast_add,Nat.cast_one]
  refine (shuffle_bound j _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact Finset.expect_le Finset.univ_nonempty fun _ _ ↦
    Finset.expect_le Finset.univ_nonempty fun _ _ ↦ hu j _ (ho j) _

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.Orientation
