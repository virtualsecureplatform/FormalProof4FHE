import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstFragileVote

/-! # A polynomial-size majority reader for a whole balanced tag -/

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

open IntervalCover.Circuit.Gates.Validation (vote_size vote_bound votePoly)
variable {α : Type} [Fintype α] [Nonempty α]

abbrev Draws (p : ℕ) (β : Type) := Fin (2^Query.depth p k) → β

def voted (p : ℕ) (v : α → Bits k) (a : Draws k p α) : Bits k :=
  fun i ↦ Span.majority (Query.depth p k) false (fun j ↦ v (a j) i)

def biasedWord (p : ℕ) (s : Bits k) (v : α → Bits k) :=
  ∀ i, 1 ≤ (k:ℝ)^p * (𝔼 x, agreesSign (s i) (v x i))

theorem voted_bound (p : ℕ) (s : Bits k) (v : α → Bits k) (h : biasedWord k p s v) :
    1 ≤ 2 * (𝔼 a : Draws k p α, if s = voted k p v a then (1:ℝ) else 0) := by
  let m := Query.depth p k
  let lost := fun (a : Draws k p α) (i : Fin k) ↦
    if voted k p v a i ≠ s i then (1:ℝ) else 0
  have hsum : (2:ℝ)^m * (𝔼 a, ∑ i, lost a i) ≤ (k:ℝ)*((k:ℝ)^p)^2 := by
    rw [Finset.expect_sum_comm,Finset.mul_sum]
    refine (Finset.sum_le_sum fun i _ ↦ miss_bound m (s i) (fun x ↦ v x i) ((k:ℝ)^p)
      (by positivity) (h i)).trans ?_
    simp
  have hpoint (a : Draws k p α) :
      1 - (if s = voted k p v a then (1:ℝ) else 0) ≤ ∑ i, lost a i := by
    split
    · rw [sub_self]
      exact Finset.sum_nonneg fun _ _ ↦ by unfold lost; split <;> norm_num
    next hn =>
      obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
      refine le_trans ?_ (Finset.single_le_sum (f := lost a)
        (fun _ _ ↦ by unfold lost; split <;> norm_num) (Finset.mem_univ i))
      simp [lost,Ne.symm hi]
  have hh := Finset.expect_le_expect (s := Finset.univ) (fun a _ ↦ hpoint a)
  rw [Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty] at hh
  have hd : 2 * (k:ℝ) * ((k:ℝ)^p)^2 ≤ (2:ℝ)^m := by
    rw [← pow_mul,Nat.mul_comm p 2]
    have hn : 2 * k * k^(2*p) ≤ Query.budget p k := by
      unfold Query.budget
      have : 2 ≤ dimension k + 1 := by have := dimension_ge k; omega
      calc
        _ = 2 * k^(2*p) * k := by ring
        _ ≤ _ := by gcongr; omega
    exact_mod_cast hn.trans ((Nat.le_succ _).trans (Query.depth_lower p k).le)
  have hpos : 0 < (2:ℝ)^m := by positivity
  have hl : (𝔼 a, ∑ i, lost a i) ≤ 1/2 := by
    apply le_of_mul_le_mul_left _ hpos
    linarith
  linarith

omit [Fintype α] [Nonempty α] in
theorem voted_gates (p : ℕ) (u : α → Reader k) (a : Draws k p α)
    {B : Polynomial ℕ} (hu : ∀ x, Reads k (u x) (B.eval k)) :
    Reads k (fun v ↦ voted k p (fun x ↦ u x v) a) ((votePoly p B).eval k) := by
  intro i
  apply Builds.budget _ (vote_bound p k B)
  exact vote_size false (fun v j ↦ u (a j) v i)
    (fun j ↦ (hu (a j) i).budget (Nat.le_succ _))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Fragile
