import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstFragileBucketRefill

/-! # Low-digit refill success on all lines and carry-free offsets -/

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

variable (J : Attempts k)

def anyRefill (z : DigitsAt k) (v : View k) :=
  ∃ (i : Idx) (a : Offset k), refillHit k i (J i) a z v

noncomputable def linesPoly : Polynomial ℕ := (2*(Polynomial.X+1)^3)^2

theorem line_count : prime k ^ 2 ≤ linesPoly.eval k := by
  simp only [linesPoly,Polynomial.eval_pow,Polynomial.eval_mul,Polynomial.eval_ofNat,
    Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_X]
  exact (prime_bounds k).2

def indexLine (l : Fin (linesPoly.eval k + 1)) : Idx :=
  if h : l.val < prime k ^ 2 then ⟨l.val,h⟩ else
    ⟨0,lt_of_le_of_lt (Nat.zero_le _) (prime_bounds k).1⟩

theorem any_secure (hl : Hard depth) (B : Polynomial ℕ) (A : ∀ j, Attempts j)
    (ha : ∀ j, EfficientAttempts j (A j) (B.eval j)) (z : ∀ j, DigitsAt j) :
    negligible (fun j ↦ ENNReal.ofReal (plantedMass j (anyRefill j (A j) (z j)))) := by
  let L : ∀ j, BucketList j (linesPoly.eval j) := fun j _ l ↦
    refillTicket j (indexLine j l) (A j (indexLine j l)) (z j)
  refine negligible_of_le ?_ (bucket_list_secure hl (queryPoly B) linesPoly L
    (fun j _ l ↦ refill_allowed j _ _ (ha j (indexLine j l)) _))
  intro j
  apply ENNReal.ofReal_le_ofReal
  apply planted_mono
  rintro v ⟨i,a,h⟩
  let l : Fin (linesPoly.eval j + 1) := ⟨i.val,lt_trans (i.isLt.trans_le (line_count j))
    (Nat.lt_succ_self _)⟩
  have hi : indexLine j l = i := by simp [indexLine,l,i.isLt]
  refine ⟨a,l,?_⟩
  simp only [L,hi]
  exact refill_bucket j _ _ _ _ _ h

def denseRefills {α : Type} [Fintype α] (z : α → DigitsAt k) (m : ℕ) (v : View k) : Prop :=
  1 ≤ (m:ℝ) * (𝔼 x, if anyRefill k J (z x) v then (1:ℝ) else 0)

theorem mass_average {α : Type} [Fintype α] (z : α → DigitsAt k) (m : ℕ) :
    plantedMass k (denseRefills k J z m) ≤
      (m:ℝ) * (𝔼 x, plantedMass k (anyRefill k J (z x))) := by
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
  rw [← Finset.mul_expect,mul_left_comm (m:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  dsimp only
  split
  next h => exact h
  apply mul_nonneg (Nat.cast_nonneg _)
  apply Finset.expect_nonneg
  intro x _
  split <;> norm_num

theorem dense_secure (hl : Hard depth) (B P : Polynomial ℕ) (A : ∀ j, Attempts j)
    (ha : ∀ j, EfficientAttempts j (A j) (B.eval j))
    {α : ℕ → Type} [∀ j, Fintype (α j)] [∀ j, Nonempty (α j)]
    (z : ∀ j, α j → DigitsAt j) :
    negligible (fun j ↦ ENNReal.ofReal (plantedMass j
      (denseRefills j (A j) (z j) (P.eval j)))) := by
  choose x _ hx using fun j ↦ Finset.exists_max_image Finset.univ
    (fun t ↦ plantedMass j (anyRefill j (A j) (z j t))) Finset.univ_nonempty
  refine negligible_of_le ?_ (scaled P (any_secure hl B A ha (fun j ↦ z j (x j))))
  intro j
  apply ENNReal.ofReal_le_ofReal
  exact (mass_average j _ _ _).trans (mul_le_mul_of_nonneg_left
    (Finset.expect_le Finset.univ_nonempty (hx j)) (Nat.cast_nonneg _))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Fragile
