import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedOrientationMixedBound

/-! # Security on average over orders and disjoint mixed differences -/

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

noncomputable def centered (σ : Perm) :=
  ordered k D σ - Extrapolate.score (zero g N pp (fresh k)) D

theorem centered_bound (σ : Perm) :
    |centered k D σ| ≤ discrepancy k D (fun s ↦ s ∘ σ) := by
  have hz : Extrapolate.score (zero g N pp (fresh k)) D =
      𝔼 s, observe k D s (blank k) := by
    simp only [zero_score,observe_blank]
  rw [centered,ordered_eq,hz,← Finset.expect_sub_distrib]
  exact Finset.abs_expect_le _ _

theorem mass_bound :
    massAbs (centered k D) ≤ ((N : ℝ)+1) *
      (𝔼 j : Fin (N+1), 𝔼 σ : Perm, discrepancy k D (fun _ ↦ template j ∘ σ)) := by
  refine le_trans (Finset.expect_le_expect (fun σ _ ↦ centered_bound k D σ)) ?_
  unfold discrepancy
  rw [Finset.expect_comm]
  have h (s : Secret k) := orbit_bound s (difference k D s) (fun _ ↦ abs_nonneg _)
  refine le_trans (Finset.expect_le_expect fun s _ ↦ h s) ?_
  rw [← Finset.mul_expect,Finset.expect_comm]
  exact le_of_eq (congrArg (fun z : ℝ ↦ ((N:ℝ)+1) * z)
    (Finset.expect_congr rfl fun _ _ ↦ Finset.expect_comm _ _ _))

open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)
open Tangent.Clique.Direct.Flip.Original (size_eq)

theorem native_mass (hl : Hard dimension) (P : Polynomial ℕ) (O : ∀ j, ViewObserver j)
    (ho : Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Small O P) :
    negligible (fun j ↦ ENNReal.ofReal (massAbs (centered j (O j)))) := by
  obtain ⟨δ,hδ,hu⟩ := fixed_secure hl P
  refine negligible_of_le ?_ (scaled (Tangent.Clique.Direct.Flip.Original.size+1) hδ)
  intro j
  apply ENNReal.ofReal_le_ofReal
  rw [Polynomial.eval_add,Polynomial.eval_one,size_eq,Nat.cast_add,Nat.cast_one]
  refine (mass_bound j _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact Finset.expect_le Finset.univ_nonempty fun _ _ ↦
    Finset.expect_le Finset.univ_nonempty fun _ _ ↦ hu j _ (ho j) _


theorem centered_at (σ : Perm) : |centered k D σ| =
    advantage g N pp (fresh k) (D ∘ rewire k 1 σ) := by
  rw [original_order,order_action,zero_action,inv_one,one_mul,one_mul,centered]

theorem maximal_order (P : Polynomial ℕ) (hd : Within P k D) :
    ∃ O : ViewObserver k, Within P k O ∧
      ∀ σ, |centered k D σ| ≤ advantage g N pp (fresh k) O := by
  obtain ⟨σ,_,h⟩ := Finset.exists_max_image Finset.univ
    (fun τ ↦ |centered k D τ|) Finset.univ_nonempty
  refine ⟨_,within_action k D 1 σ P hd,fun τ ↦ ?_⟩
  rw [← centered_at]
  exact h τ (Finset.mem_univ _)

def MixedSecure (r : ℕ) : Prop :=
  ∀ (P : Polynomial ℕ) (O : ∀ j, ViewObserver j),
    Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Small O P →
    ∃ b : ℕ → ℝ, negligible (fun j ↦ ENNReal.ofReal (b j)) ∧
      ∀ j, 0 ≤ b j ∧ Mixed r [] (centered j (O j)) (b j)

theorem mixed_of_circular (r : ℕ) (h : Circular) : MixedSecure r := by
  intro P O ho
  choose T ht hu using fun j ↦ maximal_order j (O j) P (ho j)
  refine ⟨fun j ↦ 2^r * advantage (native j) (dimension j) (publicSamples j) (fresh j) (T j),
    ?_,fun j ↦ ⟨mul_nonneg (by positivity) ((abs_nonneg _).trans (hu j 1)),
      mixed_of_pointwise r [] _ _ (hu j)⟩⟩
  simpa only [Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_one,Nat.cast_pow,
    Nat.cast_add,Nat.cast_one,show (1:ℝ) + 1 = 2 by norm_num] using
    (scaled ((1+1)^r) (h P T ht))

theorem circular_iff_mixed (hl : Hard dimension) (r : ℕ) :
    Circular ↔ MixedSecure r := by
  refine ⟨mixed_of_circular r,?_⟩
  intro h P O ho
  obtain ⟨b,hb,hu⟩ := h P O ho
  refine negligible_of_le ?_ (scaled (loss Tangent.Clique.Direct.Flip.Original.size r 0)
    (negligible_ofReal_add hb (native_mass hl P O ho)))
  intro j
  apply ENNReal.ofReal_le_ofReal
  rw [original_order]
  exact mixed_bound _ j (size_eq j) r [] _ _ (hu j).1 (hu j).2 1

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.Orientation
