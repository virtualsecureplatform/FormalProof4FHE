import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstFragileVoteWord

/-! # Negligible planted mass for simultaneous weak predictors -/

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

open IntervalCover.Circuit.Gates.Validation (votePoly)

structure Panel (β : Type) where
  line : Fin (prime k ^ 2)
  guess : OutsideBits k → Secret k
  target : OutsideBits k → Tag k
  reader : OutsideBits k → β → Reader k

variable {α : Type} [Fintype α] [Nonempty α] (p : ℕ) (L : Panel k α)

def affordable (n : ℕ) : Prop :=
  ∀ b, BalancedTag (L.target b) ∧ ∀ x, Reads k (L.reader b x) n

def weakHit (v : View k) : Prop :=
  ∃ y, SignedSIS.Solves k v y ∧
    let s := leg k y
    let b := externalBits k (grid k L.line) s
    biasedWord k p (L.target b (hiddenBits k (grid k L.line) s))
      (fun x ↦ L.reader b x (corrected k v s (L.guess b) L.line))

def voteStrategy (a : Draws k p α) : Strategy k :=
  ⟨L.line,L.guess,L.target,fun b v ↦ voted k p (fun x ↦ L.reader b x v) a⟩

omit [Fintype α] [Nonempty α] in
theorem votes_budgeted (a : Draws k p α) {B : Polynomial ℕ} (h : affordable k L (B.eval k)) :
    Budgeted k (voteStrategy k p L a) ((votePoly p B).eval k) :=
  fun b ↦ ⟨(h b).1,voted_gates k p _ a (h b).2⟩

theorem votes_cover (v : View k) (h : weakHit k p L v) :
    1 ≤ 2 * (𝔼 a, if exposed k (voteStrategy k p L a) v then (1:ℝ) else 0) := by
  obtain ⟨y,hy,hh⟩ := h
  let s := leg k y
  let b := externalBits k (grid k L.line) s
  let u := fun x ↦ L.reader b x (corrected k v s (L.guess b) L.line)
  refine (voted_bound k p (L.target b (hiddenBits k (grid k L.line) s)) u hh).trans
    (mul_le_mul_of_nonneg_left (Finset.expect_le_expect ?_) (by norm_num))
  intro a _
  split
  next he => rw [ite_eq_left (show exposed k (voteStrategy k p L a) v from ⟨y,hy,he⟩)]
  split <;> norm_num

theorem vote_mass :
    plantedMass k (weakHit k p L) ≤
      2 * (𝔼 a, plantedMass k (exposed k (voteStrategy k p L a))) := by
  unfold plantedMass Fibers.conditioned
  conv_rhs => rhs; rw [Finset.expect_comm]
  rw [Finset.mul_expect]
  apply Finset.expect_le_expect
  intro A _
  unfold Fibers.above
  conv_rhs => rhs; rw [Finset.expect_comm]
  rw [Finset.mul_expect]
  apply Finset.expect_le_expect
  intro s _
  unfold Conditional.mean
  rw [Finset.expect_sum_comm,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro X _
  rw [← Finset.mul_expect,mul_left_comm (2:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  dsimp only
  split
  next h => exact votes_cover k p L _ h
  apply mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
  apply Finset.expect_nonneg
  intro x _
  split <;> norm_num


theorem weak_secure (hl : Hard depth) (p : ℕ) (B : Polynomial ℕ)
    {β : ℕ → Type} [∀ j, Fintype (β j)] [∀ j, Nonempty (β j)]
    (U : ∀ j, Panel j (β j)) (hu : ∀ j, affordable j (U j) (B.eval j)) :
    negligible (fun j ↦ ENNReal.ofReal (plantedMass j (weakHit j p (U j)))) := by
  choose a _ ha using fun j ↦ Finset.exists_max_image Finset.univ
    (fun t ↦ plantedMass j (exposed j (voteStrategy j p (U j) t))) Finset.univ_nonempty
  have he := exposed_secure hl (votePoly p B) (fun j ↦ voteStrategy j p (U j) (a j))
    (fun j ↦ votes_budgeted j _ _ _ (hu j))
  refine negligible_of_le ?_ (scaled 2 he)
  intro j
  apply ENNReal.ofReal_le_ofReal
  rw [Polynomial.eval_ofNat,Nat.cast_ofNat]
  exact (vote_mass j _ _).trans (mul_le_mul_of_nonneg_left
    (Finset.expect_le Finset.univ_nonempty (ha j)) (by norm_num))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Fragile
