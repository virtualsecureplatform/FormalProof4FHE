import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeParityOpening
import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstFragileVoteWord
import FormalProof4FHE.LWE.GSWOneCircularWalsh

/-! # Bounding parity prediction in the packed GSW experiment -/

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

open Triangle.FreeMask.Extract (size)
open Correction.Affine.Digits.Feedback (Plan)
open Correction.Affine.Rigidity.Public (swap)
local notation "HType" => Matrix (Fin (size k)) (Fin (count k)) R
local notation "Z" => matrixErrorSampler N (count k) (RecursiveQuadraticParameters.narrow k)
local notation "err" => ProbComp.sampleIID (count k) (fresh k)
local notation "secrets" => ($ᵗ Secret k)

abbrev Strategy (i : ℕ) :=
  Matrix (Fin (size i)) (Fin (count i)) (ZMod (modulus i)) →
  Matrix (Fin (dimension i)) (Fin (count i)) (ZMod (modulus i)) → Body i →
    Secret i → Predictor i

def feasible (G : Strategy k) (b : ℕ) := ∀ H E e s, small k (G H E e s) b

variable (p : ℕ) (G : Strategy k)

noncomputable def predicted :=
  expectation ($ᵗ HType) fun H ↦ expectation (seeds k) fun C ↦
    expectation Z fun E ↦ expectation err fun e ↦ expectation secrets fun s ↦
      if exceptional k p (G H E e s) s C then (1:ℝ) else 0

theorem predict_max {b : ℕ} (hg : feasible k G b) :
    ∃ (g : Predictor k) (s : U), small k g b ∧ predicted k p G ≤ exceptionRate k p g s := by
  obtain ⟨g,s,hs,hm⟩ := worst_predictor k p b
  refine ⟨g,s,hs,?_⟩
  let r := exceptionRate k p g s
  change predicted k p G ≤ r
  rw [predicted,← expectation_const ($ᵗ HType) r]
  apply Span.mono_E
  intro H
  rw [swap (seeds k) Z,← expectation_const Z r]
  apply Span.mono_E
  intro E
  rw [swap (seeds k) err,← expectation_const err r]
  apply Span.mono_E
  intro e
  rw [swap (seeds k) secrets,← expectation_const secrets r]
  apply Span.mono_E
  intro t
  exact hm _ _ (hg H E e t)

theorem predict_secure (hl : Hard scale) (P : Polynomial ℕ) (F : ∀ j, Strategy j)
    (hf : ∀ j, feasible j (F j) (P.eval j)) :
    negligible (fun j ↦ ENNReal.ofReal (predicted j p (F j))) := by
  choose g s hg he using fun j ↦ predict_max j p (F j) (hf j)
  exact negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (he j))
    (exception_secure hl p P g s hg)

variable (plan : Plan k) (f : Guess k) (t d : ℕ)

noncomputable def residual :=
  expectation ($ᵗ HType) fun H ↦ expectation (seeds k) fun C ↦
    expectation Z fun E ↦ expectation err fun e ↦ expectation secrets fun s ↦
      if richBox k k (concreteBlocks k H C E e (counts k C s))
        (recordAnswers k plan f t d H C E e (counts k C s)) s ∧
        ¬exceptional k p (G H E e s) s C then (1:ℝ) else 0

theorem residual_le :
    residual k p G plan f t d ≤ boxRate k plan f t d k (concreteBlocks k) := by
  unfold residual boxRate
  apply Span.mono_E
  intro H
  apply Span.mono_E
  intro C
  apply Span.mono_E
  intro E
  apply Span.mono_E
  intro e
  apply Span.mono_E
  intro s
  split
  next h => rw [ite_eq_left h.1]
  split <;> norm_num

theorem residual_bound :
    boxRate k plan f t d k (concreteBlocks k) ≤ residual k p G plan f t d + predicted k p G := by
  unfold residual predicted boxRate
  rw [← expectation_add]
  apply Span.mono_E
  intro H
  rw [← expectation_add]
  apply Span.mono_E
  intro C
  rw [← expectation_add]
  apply Span.mono_E
  intro E
  rw [← expectation_add]
  apply Span.mono_E
  intro e
  rw [← expectation_add]
  apply Span.mono_E
  intro s
  split
  next h =>
    by_cases he : exceptional k p (G H E e s) s C <;> simp [h,he]
  split_ifs <;> norm_num

theorem circular_iff_unpredictable (hl : Hard scale) (T A : Polynomial ℕ)
    (o : ∀ j, Plan j) :
    Circular ↔ ∀ (P : Polynomial ℕ) (F : ∀ j, Guess j),
      (∀ j, Fits j (F j) (P.eval j)) →
      ∃ (a : ℕ) (B : Polynomial ℕ) (g : ∀ j, Strategy j),
        (∀ j, feasible j (g j) (B.eval j)) ∧
        negligible (fun j ↦ ENNReal.ofReal
          (residual j a (g j) (o j) (F j) (T.eval j) (A.eval j))) := by
  rw [circular_iff_strips (DigitResponse.at_size hl) T A o]
  constructor
  · intro h P F hf
    refine ⟨1,0,fun _ _ _ _ _ _ _ ↦ false,?_,?_⟩
    · intro j H E e s x
      exact (Builds.constant _ false).budget (Nat.zero_le _)
    exact negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal
      (residual_le j _ _ _ _ _ _)) (h P F hf)
  intro h P F hf
  obtain ⟨a,B,g,hg,hn⟩ := h P F hf
  exact negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal
    (residual_bound j a (g j) _ _ _ _)) (negligible_ofReal_add hn (predict_secure a hl B g hg))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode.ParityList
