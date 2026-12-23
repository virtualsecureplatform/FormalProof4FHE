import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstFragileBucketResidual

/-! # Amplifying simultaneous coordinate bias without joint recovery -/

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

variable {α : Type} [Fintype α] [Nonempty α]

theorem sample_second (n : ℕ) (r : α → ℝ) (h : (𝔼 x, r x) = 0)
    (h2 : (𝔼 x, (r x)^2) ≤ 1) :
    (𝔼 a : Fin n → α, (∑ i, r (a i))^2) ≤ (n:ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let F := fun a : Fin (n+1) → α ↦ (∑ i, r (a i))^2
    let e := Fin.consEquiv (fun _ : Fin (n+1) ↦ α)
    change (𝔼 a, F a) ≤ _
    rw [← Fintype.expect_equiv e (fun p ↦ F (e p)) F (fun _ ↦ rfl),
      ← Finset.univ_product_univ,Finset.expect_product,Finset.expect_comm]
    have eq (x : α) (a : Fin n → α) :
        F (e (x,a)) = (r x)^2 + r x * (2 * ∑ i, r (a i)) + (∑ i, r (a i))^2 := by
      change (∑ i, r (Fin.cons (α := fun _ ↦ α) x a i))^2 = _
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero,Fin.cons_succ]
      ring
    simp only [eq,Finset.expect_add_distrib,← Finset.expect_mul,h,zero_mul,add_zero,
      Finset.expect_const Finset.univ_nonempty,Nat.cast_succ]
    linarith

def agreesSign (b c : Bool) : ℝ := if b = c then 1 else -1

theorem centered_second (r : α → ℝ) (hr : ∀ a, r a ^ 2 = 1) (n : ℕ) :
    (𝔼 a : Fin n → α, (∑ i, (r (a i) - 𝔼 x, r x))^2) ≤ (n:ℝ) := by
  apply sample_second n (fun x ↦ r x - 𝔼 y, r y)
  · rw [Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty,sub_self]
  simp only [sub_sq,hr,Finset.expect_add_distrib,Finset.expect_sub_distrib,← Finset.expect_mul,
    ← Finset.mul_expect,Finset.expect_const Finset.univ_nonempty]
  nlinarith [sq_nonneg (𝔼 x, r x)]

theorem vote_wrong (m : ℕ) (b : Bool) (v : Fin (2^m) → Bool)
    (hw : Span.majority m false v ≠ b) : (∑ i, agreesSign b (v i)) ≤ 0 := by
  have eq (i) : agreesSign b (v i) = (Span.vote b : ℝ) * Span.vote (v i) := by
    cases b <;> cases v i <;> norm_num [agreesSign,Span.vote]
  simp only [eq,← Finset.mul_sum,← Int.cast_sum]
  cases b <;> simp [Span.majority,Span.vote] at hw ⊢
  · exact_mod_cast hw.le
  exact_mod_cast hw

theorem miss_bound (m : ℕ) (b : Bool) (v : α → Bool) (t : ℝ) (ht : 0 ≤ t)
    (hb : 1 ≤ t * (𝔼 x, agreesSign b (v x))) :
    (2:ℝ)^m * (𝔼 a : Fin (2^m) → α, if Span.majority m false (v ∘ a) ≠ b
      then (1:ℝ) else 0) ≤ t^2 := by
  let r := fun x ↦ agreesSign b (v x)
  let d := fun a : Fin (2^m) → α ↦ ∑ i, (r (a i) - 𝔼 x, r x)
  have hv : (𝔼 a, d a ^ 2) ≤ (2:ℝ)^m := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using centered_second r
      (fun x ↦ by unfold r agreesSign; split <;> norm_num) (2^m)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^m)
  rw [mul_comm ((2:ℝ)^m) (t^2)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hv (sq_nonneg t))
  rw [Finset.mul_expect,Finset.mul_expect,Finset.mul_expect]
  apply Finset.expect_le_expect
  intro a _
  split
  next h =>
    have hh : (∑ i, r (a i)) ≤ 0 := vote_wrong m b _ h
    have hl : (2:ℝ)^m ≤ - (t * d a) := by
      simp only [d,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
        nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
      change 1 ≤ t * (𝔼 x, r x) at hb
      linarith only [mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (2:ℝ)^m),
        mul_nonpos_of_nonneg_of_nonpos ht hh]
    rw [mul_one,← sq,← mul_pow]
    simpa using pow_le_pow_left₀ (by positivity) hl 2
  simp only [mul_zero]
  positivity

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Fragile
