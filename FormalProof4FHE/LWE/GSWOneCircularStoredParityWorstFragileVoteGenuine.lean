import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstFragileVoteTail

/-! # Simultaneous weak-prediction bounds on every line of a genuine key -/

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

variable {α : Type} [Fintype α] [Nonempty α] (p : ℕ)
variable (U : α → Guess k) (c : Secret k)

def voteGuess (a : Draws k p α) : Guess k :=
  fun v ↦ combineVotes k p (fun x ↦ U x v) a

def manyStrong (s : Secret k) (X : Batch k) : Prop :=
  room k (frail k E p s (fun x ↦ U x (save (revise k E c s X)))).card

theorem many_le :
    mass k (manyStrong k E p U c) ≤ 2 * (𝔼 a, rate k (voteGuess k p U a) E c) := by
  have he (a : Draws k p α) : rate k (voteGuess k p U a) E c =
      mass k (fun s X ↦ offCenter k E s (voteGuess k p U a (save (revise k E c s X)))) := by
    simp only [rate,freshJoint,Span.bind_E,expectation_pure,mass,unusual_iff]
    rw [SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  simp_rw [he]
  unfold mass
  conv_rhs => rhs; rw [Finset.expect_comm]
  rw [Finset.mul_expect]
  apply Finset.expect_le_expect
  intro s _
  unfold expectation
  rw [Finset.expect_sum_comm,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro X _
  rw [← Finset.mul_expect,mul_left_comm (2:ℝ)]
  apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
  dsimp only
  split
  next h => exact majority_tail k E p s (fun x ↦ U x (save (revise k E c s X))) h
  apply mul_nonneg (by norm_num)
  apply Finset.expect_nonneg
  intro a _
  split <;> norm_num

theorem many_secure (hl : Hard depth) (p : ℕ) (B : Polynomial ℕ)
    {β : ℕ → Type} [∀ j, Fintype (β j)] [∀ j, Nonempty (β j)]
    (V : ∀ j, β j → Guess j) (hv : ∀ j x, Fits j (V j x) (B.eval j))
    (L : ∀ j, LayoutAt depth j) (C : ∀ j, Secret j) :
    negligible (fun j ↦ ENNReal.ofReal (mass j (manyStrong j (L j) p (V j) (C j)))) := by
  choose a _ ha using fun j ↦ Finset.exists_max_image Finset.univ
    (fun t ↦ rate j (voteGuess j p (V j) t) (L j) (C j)) Finset.univ_nonempty
  have he := rate_secure hl (IntervalCover.Circuit.Gates.Validation.votePoly p B)
    (fun j ↦ voteGuess j p (V j) (a j)) (fun j ↦ combine_fits j p _ _ (hv j)) L C
  refine negligible_of_le ?_ (scaled 2 he)
  intro j
  apply ENNReal.ofReal_le_ofReal
  rw [Polynomial.eval_ofNat,Nat.cast_ofNat]
  exact (many_le j _ _ _ _).trans (mul_le_mul_of_nonneg_left
    (Finset.expect_le Finset.univ_nonempty (ha j)) (by norm_num))

def trialStrong (s : Secret k) (X : Batch k) : Prop :=
  ∃ i : Idx, room k (frail k (grid k i) p s (fun t ↦ f (trial k i (save X) s t))).card

theorem plant_fits {B : Polynomial ℕ} (hf : Fits k f (B.eval k)) (t : Bits D) :
    Fits k (f ∘ plant k E t) ((queryPoly B).eval k) := by
  intro i
  rw [IntervalCover.Circuit.Gates.Decode.query_eval]
  exact (Correction.translate g PP (show modulus k = 2^W by unfold modulus; rfl)
    _ (hf i) (0,spread (Triangle.signal 0 t))).budget (Nat.le_succ _)

def strongLine (i : Idx) :=
  manyStrong k (grid k i) p (fun t ↦ f ∘ plant k (grid k i) t) (Swap.fallback k)

theorem trial_union :
    mass k (trialStrong k f p) ≤ ∑ i, mass k (strongLine k f p i) := by
  apply union_bound
  rintro s X _ ⟨i,h⟩
  refine ⟨i,?_⟩
  simpa only [trial,corrected,unpack,readView_storeTranscript,strongLine,manyStrong,
    Function.comp_apply] using h

theorem trial_strong_secure (hl : Hard depth) (p : ℕ) (B : Polynomial ℕ)
    (F : ∀ j, Guess j) (hf : ∀ j, Fits j (F j) (B.eval j)) :
    negligible (fun j ↦ ENNReal.ofReal (mass j (trialStrong j (F j) p))) := by
  have hi (j : ℕ) : Nonempty (Fin (prime j ^ 2)) :=
    ⟨⟨0,lt_of_le_of_lt (Nat.zero_le _) (prime_bounds j).1⟩⟩
  choose i _ hm using fun j ↦ Finset.exists_max_image Finset.univ
    (fun l ↦ mass j (strongLine j (F j) p l)) Finset.univ_nonempty
  have he := many_secure hl p (queryPoly B) (β := fun j ↦ Bits (depth j))
    (fun j t ↦ F j ∘ plant j (grid j (i j)) t) (fun j t ↦ plant_fits j _ _ (hf j) t)
    (fun j ↦ grid j (i j)) Swap.fallback
  refine negligible_of_le ?_ (scaled linesPoly he)
  intro j
  apply ENNReal.ofReal_le_ofReal
  refine (trial_union j _ _).trans ((Finset.sum_le_sum (hm j)).trans ?_)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (line_count j))
  apply Finset.expect_nonneg
  intro s _
  apply Disclosure.Selective.nonneg_mean
  intro X
  split <;> norm_num

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Fragile
