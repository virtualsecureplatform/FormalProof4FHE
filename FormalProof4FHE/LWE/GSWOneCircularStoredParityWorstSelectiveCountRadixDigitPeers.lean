import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountRadixDigitGame

/-! # Many accepted alternatives for the genuine rounded public prefix -/

open OracleComp Matrix FormalProof4FHE.LWE
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Triangle.FreeMask.Extract (size shift binary_cost)
open FormalProof4FHE.BlockBinary
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Lossy (check noise small flood)

variable (k : ℕ)
local notation "N" => dimension k
local notation "D" => size k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "AType" => Table k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "err" => ProbComp.sampleIID M (fresh k)
local notation "sig" => signal (native k) (publicSamples k)
attribute [local instance] response_dim
open Correction.Affine.Rigidity.Public.Rows.Projection
open Correction.Affine.Rigidity.Public (swap)
open GSWMixedStoredView TFHE.NoiseBounds
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open IntervalCover.Circuit.Gates.Elimination
open LeftoverHash

variable (f : Guess k) (s : Secret k) (A : Table k) (b : Body k) (W : Columns k)
variable (P : Polynomial ℕ)

def sumRange (j : ℕ) := dimension j * alphabet j + 1

def sumDigits (i : Fin (depth k)) :=
  ∑ a : Fin N, if s a then digit k (A a (slot k i)) else 0

theorem sum_bound (i : Fin (depth k)) : sumDigits k s A i < sumRange k := by
  apply Nat.lt_succ_of_le
  unfold sumDigits
  have h (a : Fin N) : (if s a then digit k (A a (slot k i)) else 0) ≤ alphabet k := by
    split
    · exact (digit_bound k _).le
    exact Nat.zero_le _
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun a _ ↦ h a)

def signatureDigits (u : Secret k) (i : Fin (depth k)) : Fin (sumRange k) :=
  ⟨sumDigits k u A i,sum_bound k u A i⟩

theorem sum_snapped (i : Fin (depth k)) :
    (binaryEmbed s ᵥ* snapped k A) (slot k i) =
      (sumDigits k s A i : R) * ↑(unitError k + 1) := by
  simp [vecMul,dotProduct,binaryEmbed,snapped,snap,sumDigits,Nat.cast_sum,Finset.sum_mul,
    ite_mul,apply_ite ((↑) : ℕ → R)]

theorem signature_pass (he : b ∈ support err) (u : Secret k)
    (h : signatureDigits k A u = signatureDigits k A s) :
    passes k A (actual k s A b) u := by
  intro i
  have heq : sumDigits k u A i = sumDigits k s A i := congrArg Fin.val (congrFun h i)
  have ht := true_pass k s A b he i
  unfold coarseResidual at ht ⊢
  rw [sum_snapped,heq,← sum_snapped]
  exact ht

theorem signature_room : ∀ᶠ j in Filter.atTop,
    Fintype.card (Fin (depth j) → Fin (sumRange j)) * 2^(scale j^5) * 2^j ≤
      2^(dimension j) := by
  let t := Polynomial.X + (1 : Polynomial ℕ)
  let n := 2*t^5
  filter_upwards [eventually_polynomial_lt (n*(32*t^2*(4*(n+1)))+1)] with j hj
  simp only [n,t,Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_pow,
    Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X] at hj
  have h : sumRange j ≤ 2^j := by
    unfold sumRange alphabet depth
    rw [dimension_exact]
    exact hj.le
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,dimension_exact]
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h _))).trans ?_
  rw [← pow_mul,← pow_add,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have ha : j * depth j + j ≤ scale j ^ 5 := by
    rw [← Nat.mul_succ]
    refine le_trans ?_ (Nat.pow_le_pow_right (show 0 < scale j by unfold scale; omega)
      (show 4 ≤ 5 by decide))
    rw [show scale j ^ 4 = scale j * scale j ^ 3 by ring]
    by_cases hz : j = 0
    · simp [hz]
    apply Nat.mul_le_mul (by unfold scale; omega)
    rw [depth,pow_succ (scale j) 2]
    have hh := Nat.mul_lt_mul_of_pos_left (show 1 < scale j by unfold scale; omega)
      (show 0 < scale j ^ 2 by unfold scale; positivity)
    simpa using hh
  omega

noncomputable def matchesDigits := Finset.univ.filter (passes k A (actual k s A b))

theorem many_pass :
    ∀ᶠ j in Filter.atTop, ∀ (X : Table j) (e : Body j),
      e ∈ support (ProbComp.sampleIID (count j) (fresh j)) →
      (expectation ($ᵗ Secret j) fun t ↦ if (matchesDigits j t X e).card < 2^(scale j^5)
        then (1:ℝ) else 0) ≤ (1/2:ℝ)^j := by
  filter_upwards [signature_room] with j hj
  intro X e he
  let ok : Secret j → Prop := fun _ ↦ True
  have hok : ∀ t, ok t := fun _ ↦ trivial
  clear_value ok
  refine le_trans ?_ (leaders_rare j (signatureDigits j X) ok
    (fun _ ↦ 0) _ hj)
  apply Span.mono_E
  intro t
  split
  next hm =>
    have hh : ahead (signatureDigits j X) ok (fun _ ↦ 0) t ⊆
        matchesDigits j t X e := by
      intro u hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,signature_pass j t X e he u
        (ahead_mem _ _ _ _ _ hu).2.1⟩
    have hl : t ∈ leaders (signatureDigits j X) ok (fun _ ↦ 0) (2^(scale j^5)) := by
      unfold leaders
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _,hok t,(Finset.card_le_card hh).trans_lt hm⟩
    rw [ite_eq_left hl]
  split <;> norm_num

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
