import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeParityGates
import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstFragileVoteWord
import FormalProof4FHE.LWE.GSWOneCircularWalsh

/-! # Any heavy parity of a second opening gives a short relation -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode.ParityList
open GSWSelfKey Prediction BoundedMoment GSWSampling Security
open RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Parity (walsh bitSign flipBy)
open Fragile (agreesSign vote_wrong)

variable {n : ℕ}

open IntervalCover.Circuit.Gates.Validation (vote_size vote_bound votePoly)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open Disclosure.Selective.Counts
open FormalProof4FHE.BlockBinary
open Filter
variable (k : ℕ)
local notation "N" => dimension k
local notation "R" => ZMod (modulus k)
local notation "W" => width k
local notation "Mat" => Matrix (Fin (scale k)) (Fin N) R
local notation "U" => Secret k
local notation "draw" => ($ᵗ Mat)

variable (p : ℕ) (g : Predictor k) (s : Secret k)
local notation "m₀" => Query.depth p k
local notation "AT" => Tape N m₀
local notation "LT" => Tape 1 m₀

def heavy (A : Mat) :=
  ∃ y : U, y ≠ s ∧ A *ᵥ binaryEmbed y = A *ᵥ binaryEmbed s ∧
    1 ≤ (k:ℝ)^p * bias y (g A)

noncomputable def score (A : Mat) (a : AT) (l : LT) :=
  if ternary k A (candidate k p g s a l A) then (1:ℝ) else 0

theorem score_bound (hk : 1 ≤ k) (A : Mat) :
    (if heavy k p g s A then (1:ℝ) else 0) ≤
      2 * (𝔼 a : AT, ∑ l : LT, score k p g s A a l) := by
  split
  next h =>
    obtain ⟨y,hy,he,hb⟩ := h
    refine (list_bound m₀ _ (by positivity) y (g A) hb (grid_size k p hk)).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Finset.expect_le_expect
    intro a _
    apply Finset.sum_le_sum
    intro l _
    unfold score
    split
    next hv =>
      have hh : sameHash k (bits k A) s y := by
        simpa only [sameHash,hash,pack_bits] using he
      have ht := hash_sis k (bits k A) s y hh hy
      rw [pack_bits,hv] at ht
      exact le_of_eq (ite_eq_left ht).symm
    split <;> norm_num
  apply mul_nonneg (by norm_num)
  exact Finset.expect_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
    unfold score
    split <;> norm_num

noncomputable def heavyRate :=
  𝔼 A : Mat, if heavy k p g s A then (1:ℝ) else 0

theorem fix_list (hk : 1 ≤ k) :
    ∃ (a : AT) (l : LT), heavyRate k p g s ≤
      (((Query.poly p).eval k : ℕ) : ℝ) * DigitResponse.kernelRate k (candidate k p g s a l) := by
  let J := fun z : AT × LT ↦ 𝔼 A, score k p g s A z.1 z.2
  obtain ⟨⟨a,l⟩,_,hm⟩ := Finset.exists_max_image Finset.univ J Finset.univ_nonempty
  refine ⟨a,l,?_⟩
  rw [DigitResponse.kernelRate,SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  have hn : 0 ≤ J (a,l) := Finset.expect_nonneg fun _ _ ↦ by
    unfold score
    split <;> norm_num
  refine (Finset.expect_le_expect (s := Finset.univ)
    (fun A _ ↦ score_bound k p g s hk A)).trans ?_
  rw [← Finset.mul_expect,Finset.expect_comm]
  have he (b : AT) : (𝔼 A, ∑ j : LT, score k p g s A b j) ≤
      (Fintype.card (LT) : ℝ) * J (a,l) := by
    rw [Finset.expect_sum_comm]
    refine (Finset.sum_le_sum (fun j _ ↦ hm (b,j) (Finset.mem_univ _))).trans ?_
    simp
  refine (mul_le_mul_of_nonneg_left
    (Finset.expect_le_expect (s := Finset.univ) (fun b _ ↦ he b)) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [Finset.expect_const Finset.univ_nonempty,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hn
  have hc : Fintype.card (LT) = 2^m₀ * 2 := by
    simp [Tape,Prediction.Bits]
  rw [hc]
  have hh := Query.depth_upper p k
  exact_mod_cast (show 2 * (2^m₀ * 2) ≤ (Query.poly p).eval k by omega)

open Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)

theorem heavy_secure (hl : Hard scale) (P : Polynomial ℕ) (G : ∀ j, Predictor j)
    (S : ∀ j, Secret j) (hg : ∀ j, small j (G j) (P.eval j)) :
    negligible (fun j ↦ ENNReal.ofReal (heavyRate j p (G j) (S j))) := by
  have h (j : ℕ) : ∃ (a : Tape (dimension j) (Query.depth p j))
      (l : Tape 1 (Query.depth p j)), 1 ≤ j → heavyRate j p (G j) (S j) ≤
      (((Query.poly p).eval j : ℕ) : ℝ) *
        DigitResponse.kernelRate j (candidate j p (G j) (S j) a l) := by
    by_cases hj : 1 ≤ j
    · obtain ⟨a,l,he⟩ := fix_list j p (G j) (S j) hj
      exact ⟨a,l,fun _ ↦ he⟩
    exact ⟨Classical.arbitrary _,Classical.arbitrary _,fun h ↦ (hj h).elim⟩
  choose a l ha using h
  have hu := DigitResponse.uniform_hard hl (Disclosure.Selective.extractPoly (votePoly p P))
    (fun j ↦ candidate j p (G j) (S j) (a j) (l j))
    (fun j ↦ candidate_fits j p _ _ _ _ P (hg j))
  refine negligible_of_eventuallyLE ?_ (scaled (Query.poly p) hu)
  filter_upwards [eventually_ge_atTop 1] with j hj
  exact ENNReal.ofReal_le_ofReal (ha j hj)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode.ParityList
