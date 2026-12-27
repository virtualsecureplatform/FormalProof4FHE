import FormalProof4FHE.LWE.GSWOneCircularOrdinaryTestComparison
import FormalProof4FHE.LWE.GSWOneCircularNativeProtocolProtocols

/-! # Price of a projection match by the rank of the change matrix -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.OrdinaryRank
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open HelperEntropy (resample force resample_square)
open OrdinaryTest (selected entered free bias test)
open ZeroResponse (mask)
open SimultaneousKeys (seeds)
open SameResponse (negate)
open OppositePlant (plant)
open NativeSpan (mass applyRow matrix_kernel)
open PlantedMasks (delta pulse pulse_mean total_energy)

/-! ## A diagonal estimate for planting with real tests of bounded rank -/

section

variable {I : Type} [Fintype I] {b : ℝ}

theorem diagonal (A : Matrix I I ℝ) (h : ∀ i, (∑ j, A i j ^ 2) ≤ b) :
    (∑ i, A i i ^ 2) ≤ A.rank * b := by
  obtain ⟨P,hp,he⟩ := matrix_kernel A
  rw [← hp,mass,Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [he i i]
  exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (P i) (A i)).trans
    (mul_le_mul_of_nonneg_left (h i) (by positivity))

end

section

variable {n : ℕ} {G : Type} [Fintype G] [AddCommGroup G]
local notation "X" => Bits n
local notation "R" => Fin n → G
local notation "K" => (Fintype.card G : ℝ)

noncomputable def changes (s : X) (J : X → (R) → ℝ) : Matrix (X) (X) ℝ :=
  Matrix.of fun t u ↦ delta s u (J t)

theorem changes_rank (s : X) (J : X → (R) → ℝ) :
    (changes s J).rank ≤ (Matrix.of J).rank := by
  let T := Matrix.of fun (C : R) (u : X) ↦ pulse s u C / Fintype.card (R)
  have hx : changes s J = Matrix.of J * T := by
    ext t u
    change delta s u (J t) = ∑ C : R, J t C * (pulse s u C / Fintype.card (R))
    rw [← pulse_mean,Fintype.expect_eq_sum_div_card]
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hx]
  exact Matrix.rank_mul_le_left _ _

theorem price (s : X) (J : X → (R) → ℝ) (h : ∀ t C, |J t C| ≤ 1) :
    (∑ t, (delta s t (J t))^2) ≤ (Matrix.of J).rank * K := by
  refine (diagonal (changes s J) (fun i ↦ total_energy s (J i) (h i))).trans ?_
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (changes_rank s J)) (by positivity)

end

/-! ## Averaging masks and their auxiliary randomness before testing rank -/

section

variable {I X Y : Type} [Fintype X] [Fintype Y]

theorem compose_rank (F : I → X → ℝ) (W : Y → ProbComp X) :
    (Matrix.of (fun i y ↦ expectation (W y) (F i))).rank ≤ (Matrix.of F).rank := by
  let J := Matrix.of fun x y ↦ Pr[= x | W y].toReal
  have he : Matrix.of (fun i y ↦ expectation (W y) (F i)) = Matrix.of F * J := by
    ext i y
    exact Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
  rw [he]
  exact Matrix.rank_mul_le_left _ _

omit [Fintype Y] in
theorem unit (P : ProbComp X) (F : X → ℝ) (h : ∀ x, |F x| ≤ 1) :
    |expectation P F| ≤ 1 := by
  refine le_trans (b := expectation P (fun _ ↦ 1)) ?_ (expectation_one _).le
  unfold expectation
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ ↦ ?_)
  rw [abs_mul,abs_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_mul_of_nonneg_left (h _) ENNReal.toReal_nonneg

end

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Mask" => PlantedMasks.Mask k

local notation "flip" => negate (dimension k)
local notation "classOf" => SameResponse.tag (ZeroResponse.first k)
local notation "Table" => Bits (dimension k) → PlantedMasks.Mask k → ℝ
local notation "Rows" => Fin (dimension k) → HelperEntropy.Image k

noncomputable def response (T : Table) (s t : Ks) (C : Rows) :=
  expectation (seeds k) fun x ↦ T t (mask k (Matrix.of C) x + selected k s)

theorem response_rank (T : Table) (s : Ks) :
    (Matrix.of (response k T s)).rank ≤ (Matrix.of T).rank := by
  let W := fun C : Rows ↦ (fun x ↦ mask k (Matrix.of C) x + selected k s) <$> seeds k
  simpa only [W,expectation_map,response] using! compose_rank T W

theorem unit_response (T : Table) (h : ∀ t A, |T t A| ≤ 1) (s t : Ks) (C : Rows) :
    |response k T s t C| ≤ 1 := unit _ _ (fun _ ↦ h t _)

noncomputable def change (T : Table) (s t : Ks) :=
  delta s t (response k T s t)

theorem representation (T : Table) :
    bias k T = resample classOf (fun s y ↦ change k T s (flip y)) := by
  unfold OrdinaryTest.bias entered free resample
  rw [← Finset.expect_sub_distrib]
  exact Finset.expect_congr rfl fun s _ ↦ by rw [← Finset.expect_sub_distrib]; rfl

end

end FormalProof4FHE.LWE.GSWOneCircular.OrdinaryRank
