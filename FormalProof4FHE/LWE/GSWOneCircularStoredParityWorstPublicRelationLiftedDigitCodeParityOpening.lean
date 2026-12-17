import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeParityHeavy
import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstFragileVoteWord
import FormalProof4FHE.LWE.GSWOneCircularWalsh

/-! # No correlated alternative opening, even with independent advice -/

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

def exceptional (p : ℕ) (g : Predictor k) (s : U) (C : Seed k) :=
  ∃ y : U, y ≠ s ∧ counts k C y = counts k C s ∧
    1 ≤ (k:ℝ)^p * |bias y (g (pack k C))|

def negate (g : Predictor k) : Predictor k := fun A x ↦ !(g A x)

theorem negate_small (g : Predictor k) {b : ℕ} (h : small k g b) :
    small k (negate k g) (b+1) := fun x ↦
  combine (h x) (.constant _ false) (fun y _ ↦ !y)

theorem opposite (y : Prediction.Bits n) (f : Prediction.Bits n → Bool) :
    bias y (fun x ↦ !(f x)) = -bias y f := by
  unfold bias
  rw [← Finset.expect_neg_distrib]
  apply Finset.expect_congr rfl
  intro x _
  dsimp only
  cases dotBit y x <;> cases f x <;> norm_num [agreesSign]

noncomputable def exceptionRate (p : ℕ) (g : Predictor k) (s : U) :=
  expectation (seeds k) fun C ↦ if exceptional k p g s C then (1:ℝ) else 0

theorem exception_bound (p : ℕ) (g : Predictor k) (s : U) :
    exceptionRate k p g s ≤ heavyRate k p g s + heavyRate k p (negate k g) s := by
  unfold exceptionRate heavyRate
  simp only [Fintype.expect_eq_sum_div_card,← SquaredBias.expectation_uniform_eq_sum_div,
    ← expectation_congr_evalDist (uniform_matrix k),expectation_map,← expectation_add]
  apply Span.mono_E
  intro C
  split
  next h =>
    obtain ⟨y,hy,hc,hb⟩ := h
    have he : pack k C *ᵥ binaryEmbed y = pack k C *ᵥ binaryEmbed s := by
      funext i
      rw [pack_mul,pack_mul,hc]
    rcases le_total 0 (bias y (g (pack k C))) with ha|ha
    · rw [abs_of_nonneg ha] at hb
      rw [ite_eq_left (show heavy k p g s (pack k C) from ⟨y,hy,he,hb⟩)]
      split <;> norm_num
    rw [abs_of_nonpos ha,← opposite] at hb
    rw [ite_eq_left (show heavy k p (negate k g) s (pack k C) from ⟨y,hy,he,hb⟩)]
    split <;> norm_num
  split_ifs <;> norm_num

theorem exception_secure (hl : Hard scale) (p : ℕ) (P : Polynomial ℕ) (G : ∀ j, Predictor j)
    (S : ∀ j, Secret j) (hg : ∀ j, small j (G j) (P.eval j)) :
    negligible (fun j ↦ ENNReal.ofReal (exceptionRate j p (G j) (S j))) := by
  have hn (j : ℕ) : small j (negate j (G j)) ((P+1).eval j) := by
    rw [Polynomial.eval_add,Polynomial.eval_one]
    exact negate_small j _ (hg j)
  exact negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (exception_bound j p (G j) (S j)))
    (negligible_ofReal_add (heavy_secure p hl P G S hg)
      (heavy_secure p hl (P+1) _ S hn))

theorem worst_predictor (p b : ℕ) :
    ∃ (g : Predictor k) (s : U), small k g b ∧
      ∀ (f : Predictor k) (t : U), small k f b →
        exceptionRate k p f t ≤ exceptionRate k p g s := by
  let T := Finset.univ.filter fun z : Predictor k × U ↦ small k z.1 b
  have hn : T.Nonempty := by
    refine ⟨(fun _ _ ↦ false,fun _ ↦ false),Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
    exact fun _ ↦ (Builds.constant _ false).budget (Nat.zero_le b)
  obtain ⟨⟨g,s⟩,hs,hm⟩ := Finset.exists_max_image T
    (fun z ↦ exceptionRate k p z.1 z.2) hn
  exact ⟨g,s,(Finset.mem_filter.mp hs).2,fun f t h ↦
    hm (f,t) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)⟩

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode.ParityList
