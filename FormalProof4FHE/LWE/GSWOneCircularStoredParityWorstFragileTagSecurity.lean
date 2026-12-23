import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstFragileTag

/-! # Partial prediction on genuine stored keys -/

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


local notation "H" => HalfAt r k
local notation "I" => Fin (r k)
local notation "phaseAt" => Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.phase g PP
open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled point_mix signed_prod SignedCost)

local notation "Idx" => Fin (prime k ^ 2)
variable (τ : Fin (prime k ^ 2) → Tag k) (u : Fin (prime k ^ 2) → Reader k)

def someTag (a s : Secret k) (X : Batch k) : Prop :=
  ∃ i : Idx, matchesTag k (grid k i) a (τ i) (u i) s X

/-- The set of bodies and the choice of line can depend on the sample. -/
def certifiedTag (c : ℕ) (s : Secret k) (X : Batch k) : Prop :=
  ∃ (T : Finset (Fin M)) (i : Idx) (U : Finset (Fin N)),
    covers k T i U ∧ U.card ≤ allowance k c ∧
    ∀ Y : Batch k, Y.1 = X.1 → (∀ j ∈ T, Y.2 j = X.2 j) →
      τ i (hiddenBits k (grid k i) s) = u i (save Y)

theorem certified_le (c : ℕ) :
    mass k (certifiedTag k τ u c) ≤ (↑(((Polynomial.X+1)^c : Polynomial ℕ).eval k) : ℝ) *
      (𝔼 a, mass k (someTag k τ u a)) := by
  let m := ((Polynomial.X+1)^c : Polynomial ℕ).eval k
  unfold mass
  conv_rhs => rhs; rw [Finset.expect_comm]
  rw [Finset.mul_expect]
  apply Finset.expect_le_expect
  intro s _
  unfold expectation
  rw [Finset.expect_sum_comm,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro X _
  rw [← Finset.mul_expect,mul_left_comm (m:ℝ)]
  apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
  have hp : 0 ≤ 𝔼 a, if someTag k τ u a s X then (1:ℝ) else 0 := by
    apply Finset.expect_nonneg
    intro a _
    split <;> norm_num
  dsimp only
  split
  next h =>
    obtain ⟨T,i,U,hc,hu,ht⟩ := h
    have hh : 2^U.card ≤ m := (Nat.pow_le_pow_right (by decide) hu).trans (cost k c)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (by exact_mod_cast hh :
      (2:ℝ)^U.card ≤ (m:ℝ)) hp)
    apply guess_bound k U s
    intro a ha
    refine ⟨i,ht _ rfl ?_⟩
    intro j hj
    simp only [revise,Pi.sub_apply,preserve k T i U hc a _ ha j hj,sub_zero]
  exact mul_nonneg (Nat.cast_nonneg _) hp

variable (B : Polynomial ℕ) (T : ∀ j, Fin (prime j ^ 2) → Tag j)
  (U : ∀ j, Fin (prime j ^ 2) → Reader j)
  (ht : ∀ j i, BalancedTag (T j i)) (hu : ∀ j i, Reads j (U j i) (B.eval j))
include ht hu

theorem some_secure (hl : Hard depth) :
    negligible (fun j ↦ ENNReal.ofReal (𝔼 a, mass j (someTag j (T j) (U j) a))) := by
  obtain ⟨δ,hd,hn,hb⟩ := tag_uniform hl B
  let P : Polynomial ℕ := (2 * (Polynomial.X+1)^3)^2
  refine negligible_of_le ?_ (scaled P
    (negligible_ofReal_add DiscreteGaussianTail.half_pow_negligible hn))
  intro j
  apply ENNReal.ofReal_le_ofReal
  apply Finset.expect_le Finset.univ_nonempty
  intro a _
  refine (union_bound j _ (fun i ↦ matchesTag j (grid j i) a (T j i) (U j i))
    (fun _ _ _ h ↦ h)).trans ?_
  refine (Finset.sum_le_sum (fun i _ ↦ hb j _ a _ _ (ht j i) (hu j i))).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (add_nonneg (by positivity) (hd j))
  rw [Nat.cast_le]
  simp only [P,Polynomial.eval_pow,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_X,
    Polynomial.eval_one,Polynomial.eval_ofNat]
  exact (prime_bounds j).2

theorem certified_tag_secure (hl : Hard depth) (c : ℕ) :
    negligible (fun j ↦ ENNReal.ofReal (mass j (certifiedTag j (T j) (U j) c))) :=
  negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (certified_le j _ _ c))
    (scaled ((Polynomial.X+1)^c) (some_secure B T U ht hu hl))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Fragile
