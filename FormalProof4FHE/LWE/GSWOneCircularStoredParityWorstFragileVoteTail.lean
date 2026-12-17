import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstFragileVoteTrial

/-! # Counting the coordinates with a weak prediction advantage -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Fragile
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent Tangent.Clique.Direct.Reorder.Block.Fixed
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Restriction
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public (verify verified)
open Correction.Affine.Rigidity.Public.Rows.Projection (depth)

variable (k : ℕ) (f : Guess k)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "g" => native k
local notation "PP" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "fixedKey" => fixedRealView (p := publicSamples k) (native k) (fresh k)
variable {r : ℕ → ℕ} (e : LayoutAt r k)


local notation "phaseAt" => Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.phase g PP
open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled point_mix signed_prod SignedCost)

open Correction.Affine.Digits
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
local notation "j₀" => Swap.first k

local notation "Idx" => Fin (prime k ^ 2)

local notation "D" => depth k
local notation "Out" => Bits (N - D)
variable (E : LayoutAt depth k)
local notation "joinE" => Restriction.join E Bool

local notation "read" => unpack g PP
local notation "W" => width k
local notation "Pair" => Triangle.Index (depth k)
local notation "Z" => Orbit.Pivots (modulus k) (depth k)
local notation "spread" => Orbit.spread E g PP
local notation "extract" => Orbit.extract E g PP (Orbit.levels k)

open IntervalCover.Circuit.Gates.Validation (vote_size votePoly vote_bound)
variable {α : Type} [Fintype α] [Nonempty α] (p : ℕ)

noncomputable def frail (s : Secret k) (u : α → Secret k) :=
  Finset.univ.filter fun i : Fin D ↦
    (k:ℝ)^p * (𝔼 x, agreesSign (s (E (.inl i))) (u x (E (.inl i)))) < 1

def combineVotes (u : α → Secret k) (a : Draws k p α) : Secret k :=
  fun i ↦ Span.majority (Query.depth p k) false (fun j ↦ u (a j) i)

omit [Fintype α] [Nonempty α] in
theorem combine_fits (u : α → Guess k) (a : Draws k p α)
    {B : Polynomial ℕ} (hu : ∀ x, Fits k (u x) (B.eval k)) :
    Fits k (fun v ↦ combineVotes k p (fun x ↦ u x v) a) ((votePoly p B).eval k) := by
  intro i
  apply Builds.budget _ (vote_bound p k B)
  exact vote_size false (fun v j ↦ u (a j) v i)
    (fun j ↦ (hu (a j) i).budget (Nat.le_succ _))

theorem majority_tail (s : Secret k) (u : α → Secret k)
    (h : room k (frail k E p s u).card) :
    1 ≤ 2 * (𝔼 a : Draws k p α, if offCenter k E s (combineVotes k p u a)
      then (1:ℝ) else 0) := by
  let m := Query.depth p k
  let bad := frail k E p s u
  let lost := fun (a : Draws k p α) (i : Fin D) ↦
    if i ∉ bad ∧ combineVotes k p u a (E (.inl i)) ≠ s (E (.inl i)) then (1:ℝ) else 0
  have each (i : Fin D) : (2:ℝ)^m * (𝔼 a, lost a i) ≤ ((k:ℝ)^p)^2 := by
    by_cases hi : i ∈ bad
    · simp [lost,hi]
    have hb := hi
    simp only [bad,frail,Finset.mem_filter,Finset.mem_univ,true_and,not_lt] at hb
    simp only [lost,hi,not_false_eq_true,true_and]
    exact miss_bound m (s (E (.inl i))) (fun x ↦ u x (E (.inl i))) ((k:ℝ)^p) (by positivity) hb
  have hsum : (2:ℝ)^m * (𝔼 a, ∑ i, lost a i) ≤ (D:ℝ)*((k:ℝ)^p)^2 := by
    rw [Finset.expect_sum_comm,Finset.mul_sum]
    refine (Finset.sum_le_sum (fun i _ ↦ each i)).trans ?_
    simp
  have hpoint (a : Draws k p α) :
      1 - (if offCenter k E s (combineVotes k p u a) then (1:ℝ) else 0) ≤ ∑ i, lost a i := by
    have nn (i) : 0 ≤ lost a i := by unfold lost; split <;> norm_num
    split
    · rw [sub_self]
      exact Finset.sum_nonneg fun _ _ ↦ nn _
    next hn =>
      have he : ∃ i, i ∉ bad ∧ combineVotes k p u a (E (.inl i)) ≠ s (E (.inl i)) := by
        by_contra! hx
        apply hn
        apply away k h
        apply Finset.card_le_card
        intro i hi
        by_contra hni
        exact (Finset.mem_filter.mp hi).2 (hx i hni).symm
      obtain ⟨i,hi⟩ := he
      refine le_trans ?_ (Finset.single_le_sum (f := lost a)
        (fun _ _ ↦ nn _) (Finset.mem_univ i))
      simp [lost,hi]
  have hh := Finset.expect_le_expect (s := Finset.univ) (fun a _ ↦ hpoint a)
  rw [Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty] at hh
  have hd : 2 * (D:ℝ) * ((k:ℝ)^p)^2 ≤ (2:ℝ)^m := by
    rw [← pow_mul,Nat.mul_comm p 2]
    have hn : 2 * D * k^(2*p) ≤ Query.budget p k := by
      unfold Query.budget
      have hD : 2 * D ≤ dimension k + 1 := by
        unfold dimension RecursiveFeatureBootstrapParameters.dimension
          RecursiveFeaturePublicKeyParameters.dimension binaryDimension depth scale
        nlinarith [Nat.pow_le_pow_right (show 0 < k+1 by omega) (show 2 ≤ 5 by decide)]
      exact (Nat.mul_le_mul_right _ hD).trans (Nat.le_mul_of_pos_right _ (by omega))
    exact_mod_cast hn.trans ((Nat.le_succ _).trans (Query.depth_lower p k).le)
  have hpos : 0 < (2:ℝ)^m := by positivity
  have hl : (𝔼 a, ∑ i, lost a i) ≤ 1/2 := by
    apply le_of_mul_le_mul_left _ hpos
    linarith
  linarith

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Fragile
