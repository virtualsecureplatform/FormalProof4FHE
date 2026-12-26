import FormalProof4FHE.LWE.GSWOneCircularNativeFlipGates

/-! # Uniform neighbor differences control every edge of the Boolean cube -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeFlip
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary

open HelperEntropy

open NativeHints

open NativeAux

open Tangent.Clique.Direct
open Tangent.Clique.Direct.Complement (applyTo publicMap flipRaw)
open Tangent.Clique.Direct.Complement.Single (gradient value)
open Interaction (Groups)
open Extrapolate (score delta)

variable {n : ℕ}
local notation "Q" => Finset (Fin n)
local notation "step" => Complement.Single.toggle

theorem commute (i j : Fin n) (A : Q) : step i (step j A) = step j (step i A) := by
  ext u
  simp only [Complement.Single.member]
  by_cases hi : u = i <;> by_cases hj : u = j <;> subst_vars <;> simp_all

noncomputable def edge (F : (Q) → ℝ) (i : Fin n) (A : Q) : ℝ := F A - F (step i A)

theorem edge_equation (F : (Q) → ℝ) (i : Fin n) (A : Q) :
    ∑ j, (edge F i A - edge F i (step j A)) =
      (n:ℝ) * (gradient F A - gradient F (step i A)) := by
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast Fin.pos i |>.ne'
  have he (j : Fin n) : step i (step j A) = step j (step i A) := commute _ _ _
  simp only [edge,he,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,Complement.Single.gradient,Fintype.expect_eq_sum_div_card]
  field_simp
  ring

theorem edge_upper (F : (Q) → ℝ) {ε : ℝ} (h : ∀ A, |gradient F A| ≤ ε)
    (i : Fin n) (A : Q) : edge F i A ≤ (n:ℝ) * ε := by
  obtain ⟨B,_,hb⟩ := Finset.exists_max_image Finset.univ (edge F i) Finset.univ_nonempty
  refine (hb A (Finset.mem_univ _)).trans ?_
  have hl := Finset.single_le_sum (s := Finset.univ)
    (f := fun j ↦ edge F i B - edge F i (step j B))
    (fun j _ ↦ sub_nonneg.mpr (hb _ (Finset.mem_univ _))) (Finset.mem_univ i)
  have hs : edge F i (step i B) = -edge F i B := by
    rw [edge,Complement.Single.involutive i B,edge,neg_sub]
  rw [hs,edge_equation] at hl
  have hu := sub_le_sub (abs_le.mp (h B)).2 (abs_le.mp (h (step i B))).1
  linarith only [hl,mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg n : (0:ℝ) ≤ n)]

theorem edge_bound (F : (Q) → ℝ) {ε : ℝ} (h : ∀ A, |gradient F A| ≤ ε)
    (i : Fin n) (A : Q) : |F A - F (step i A)| ≤ (n:ℝ) * ε := by
  have hu := edge_upper F h i (step i A)
  rw [edge,Complement.Single.involutive i A] at hu
  exact abs_sub_le_iff.mpr ⟨edge_upper F h i A,hu⟩

theorem path_bound (F : (Q) → ℝ) {ε : ℝ} (h : ∀ A, |gradient F A| ≤ ε) (A : Q) :
    |F ∅ - F A| ≤ (A.card:ℝ) * ((n:ℝ) * ε) := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert i A hi ih =>
    have he := edge_bound F h i A
    rw [Complement.Single.toggle,ite_eq_right hi] at he
    rw [Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact (abs_sub_le _ _ _).trans (add_le_add ih he)

end FormalProof4FHE.LWE.GSWOneCircular.NativeFlip
