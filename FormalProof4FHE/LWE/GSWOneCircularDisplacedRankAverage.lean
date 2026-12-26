import FormalProof4FHE.LWE.GSWOneCircularDisplacedBlocksSecurity
import FormalProof4FHE.LWE.GSWOneCircularNativeSpanRank

/-! # Selecting a test of the LWE block using real rank -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.DisplacedRank

open GSWSelfKey Prediction GSWSampling Security GSWStoredSecurityView
open RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit (Mixture)
open NativeBlock (Price)
open Extrapolate (score)
open NativeSpan (applyRow mass weighted matrix_kernel)

/-! ## Diagonal averages on a selected block -/

section

variable {I : Type} [Fintype I]

theorem absolute (B : I → I → ℝ) : mass (fun i j ↦ |B i j|) = mass B := by
  simp only [mass,sq_abs]

variable [Nonempty I]

theorem energy {δ : ℝ} (B : I → I → ℝ) (hw : ∀ i j, |B i j| ≤ 1)
    (he : ∀ j, (𝔼 i, |B i j|) ≤ δ) :
    mass B ≤ (Fintype.card I:ℝ)^2 * δ := by
  rw [mass,Finset.sum_comm]
  have h (j : I) (_ : j ∈ Finset.univ) :
      (∑ i, B i j ^ 2) ≤ δ * (Fintype.card I:ℝ) := by
    have ht := he j
    rw [Fintype.expect_eq_sum_div_card,div_le_iff₀ (by positivity)] at ht
    refine le_trans (Finset.sum_le_sum ?_) ht
    intro i _
    rw [← sq_abs,sq]
    exact mul_le_of_le_one_right (abs_nonneg _) (hw i j)
  refine le_trans (Finset.sum_le_sum h) ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact le_of_eq (by ring)

theorem diagonal {δ : ℝ} (K B : I → I → ℝ)
    (hk : ∀ i, B i i = applyRow K i (B i))
    (hw : ∀ i j, |B i j| ≤ 1) (he : ∀ j, (𝔼 i, |B i j|) ≤ δ) :
    (𝔼 i, |B i i|)^2 ≤ mass K * δ := by
  have hs : (∑ i, |B i i|) ≤
      ∑ i, applyRow (fun x y ↦ |K x y|) i (fun j ↦ |B i j|) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [hk i]
    simpa only [applyRow,abs_mul] using
      Finset.abs_sum_le_sum_abs (fun j ↦ K i j * B i j) Finset.univ
  have ha := weighted (fun i j ↦ |K i j|) (fun i j ↦ |B i j|)
  rw [absolute,absolute] at ha
  rw [Fintype.expect_eq_sum_div_card,div_pow,div_le_iff₀ (by positivity)]
  refine le_trans (pow_le_pow_left₀ (by positivity) hs 2) (ha.trans ?_)
  refine le_trans (mul_le_mul_of_nonneg_left (energy B hw he) (by unfold mass; positivity)) ?_
  exact le_of_eq (by ring)

end

/-! ## Transporting a real linear combination through an experiment -/

section

open BoundedMoment (expectation)

variable {X : Type} [Fintype X] {I : Type} [Fintype I]

theorem project_score (K : I → I → ℝ) (F : I → X → ProbComp Bool)
    (h : ∀ x i, Pr[= true | F i x].toReal =
      applyRow K i (fun j ↦ Pr[= true | F j x].toReal)) (P : ProbComp X) (i : I) :
    score P (F i) = applyRow K i (fun j ↦ score P (F j)) := by
  simp only [score,PartialSearch.event,expectation,applyRow]
  conv_lhs =>
    arg 2
    ext x
    rw [h x i,applyRow,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ ↦ mul_left_comm _ _ _

theorem project_difference (K : I → I → ℝ) (F : I → X → ProbComp Bool)
    (h : ∀ x i, Pr[= true | F i x].toReal =
      applyRow K i (fun j ↦ Pr[= true | F j x].toReal)) (P Q : ProbComp X) (i : I) :
    score P (F i) - score Q (F i) =
      applyRow K i (fun j ↦ score P (F j) - score Q (F j)) := by
  rw [project_score K F h P i,project_score K F h Q i]
  simp only [applyRow,mul_sub,Finset.sum_sub_distrib]

end

/-! ## Selecting tests from a small real row space -/

section

variable (k : ℕ)
local notation "N" => dimension k

open Restriction (join)
open NativeBlock (loss row)
variable (χ : ProbComp (ZMod (modulus k)))
local notation "Check" => HelperEntropy.Observation k → ProbComp Bool
local notation "Wires" => HelperEntropy.signals k
local notation "unif" => ($ᵗ (HelperEntropy.Observation k))
local notation "trial" => Tangent.Twin.fixed χ (count k)

theorem single {d r : ℕ} {δ : ℝ} (hp : Price k χ d r 1 δ)
    (e : Fin d ⊕ Fin (N-d) ≃ Fin N) (b : Bits (N-d))
    (F : Check) (hf : Mixture Wires F r) :
    (𝔼 a, loss k χ F (join e Bool (a,b))) ≤ δ :=
  hp e b Unit (by simp) (fun _ ↦ ()) (fun _ ↦ F) (fun _ ↦ hf)

theorem compressed {d r : ℕ} {δ : ℝ} (hp : Price k χ d r 1 δ)
    (e : Fin d ⊕ Fin (N-d) ≃ Fin N) (b : Bits (N-d))
    (F : Bits d → (Check)) (hf : ∀ a, Mixture Wires (F a) r)
    (K : Bits d → Bits d → ℝ)
    (h : ∀ X i, row k (F i) X = applyRow K i (fun j ↦ row k (F j) X)) :
    (𝔼 a, loss k χ (F a) (join e Bool (a,b)))^2 ≤ mass K * δ := by
  let B := fun i j : Bits d ↦ score (trial (join e Bool (i,b))) (F j) - score unif (F j)
  refine diagonal K B ?_ (fun i j ↦ NativeBlock.loss_unit k χ (F j) _)
    (fun j ↦ single k χ hp e b (F j) (hf j))
  intro i
  exact project_difference K F h _ _ i

theorem ranked {d r : ℕ} {δ : ℝ} (hp : Price k χ d r 1 δ)
    (e : Fin d ⊕ Fin (N-d) ≃ Fin N) (b : Bits (N-d))
    (F : Bits d → (Check)) (hf : ∀ a, Mixture Wires (F a) r) :
    (𝔼 a, loss k χ (F a) (join e Bool (a,b)))^2 ≤
      ((Matrix.of fun X (a : Bits d) ↦ row k (F a) X).rank:ℝ) * δ := by
  obtain ⟨K,hK,h⟩ := matrix_kernel (Matrix.of fun X (a : Bits d) ↦ row k (F a) X)
  rw [← hK]
  exact compressed k χ hp e b F hf K h

end

end FormalProof4FHE.LWE.GSWOneCircular.DisplacedRank
