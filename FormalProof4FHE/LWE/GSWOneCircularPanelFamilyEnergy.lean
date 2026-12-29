import FormalProof4FHE.LWE.GSWOneCircularStableVerticesSecurity

/-! # An energy bound for readers indexed by arbitrary finite sets -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PanelFamily
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open UniformCharge (eval)
open NativeSpan (matrix_kernel)
open NativeDiagonal (probe)

section
variable {S J : Type} [Fintype S] [Fintype J] {n : ℕ}

theorem selected [Nonempty S] (w l : ℕ) (a : S → J) (f : J → S → ℝ)
    (hf : ∀ j, (∑ s, (f j s)^2) ≤ l)
    (h : Fintype.card J * l * 2^(2*w) ≤ Fintype.card S) :
    (𝔼 s, |f (a s) s|) ≤ (1/2:ℝ)^w := by
  have hh : (∑ s, (f (a s) s)^2) ≤ (Fintype.card J:ℝ) * l := by
    calc
      _ ≤ ∑ s, ∑ j, (f j s)^2 := Finset.sum_le_sum fun s _ ↦
        Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (a s))
      _ ≤ ∑ _ : J, (l:ℝ) := by rw [Finset.sum_comm]; exact Finset.sum_le_sum fun j _ ↦ hf j
      _ = _ := by simp
  have hb := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset S)
    (fun _ ↦ (1:ℝ)) (fun s ↦ |f (a s) s|)
  simp only [one_mul,one_pow,sq_abs,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at hb
  rw [Fintype.expect_eq_sum_div_card,div_le_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  refine hb.trans <| (mul_le_mul_of_nonneg_left hh (by positivity)).trans ?_
  rw [mul_pow,← pow_mul,Nat.mul_comm w 2,div_pow,one_pow,one_div,inv_mul_eq_div,
    le_div_iff₀ (by positivity),sq,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact_mod_cast h

theorem ranked (s : S → Bits n) (hs : Function.Injective s) (F : S → Bits n → ℝ)
    (hb : ∀ i x, |F i x| ≤ 1) :
    (∑ i, (probe (s i) (F i))^2) ≤ (Matrix.of F).rank := by
  obtain ⟨K,hK,h⟩ := matrix_kernel (Matrix.of F)
  rw [← hK]
  refine (Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
    NativeDiagonal.one_row (s i) (F i) (hb i) K (h i)).trans ?_
  rw [← Finset.sum_mul,Finset.sum_comm]
  have hh (y : Bits n) :
      (∑ i, (probe (s i) (fun x ↦ K x y))^2) ≤ ∑ b, (probe b (fun x ↦ K x y))^2 := by
    rw [← Finset.sum_image (f := fun b ↦ (probe b (fun x ↦ K x y))^2) hs.injOn]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ ↦ sq_nonneg _)
  refine (mul_le_mul_of_nonneg_right (Finset.sum_le_sum (fun i _ ↦ hh i)) (by positivity)).trans ?_
  simp only [NativeDiagonal.parseval,← Finset.sum_div,div_mul_cancel₀ _ (by positivity :
    (Fintype.card (Bits n):ℝ) ≠ 0)]
  rw [Finset.sum_comm]
  exact le_rfl

end
section
variable (k : ℕ)
local notation "offer" => ViewObserver k
local notation "Obs" => HelperEntropy.Observation k
local notation "Ks" => Bits (dimension k)
local notation "Col" => Fin (count k)

variable {S : Type} [Fintype S]

noncomputable def rows (D : S → offer) (c : Col) (j : ℕ) (X : Obs) (i : S) (x : Ks) :=
  eval k (D i) (X + RowColumn.change k c j x 0)

/-- Each matrix holds all tests fixed and varies just one digit of one
mask column. The public base input is arbitrary. -/
def Rank (D : S → offer) (l : ℕ) :=
  ∀ c j X, (Matrix.of (rows k D c j X)).rank ≤ l

def Energy (s : S → Ks) (D : S → offer) (l : ℕ) :=
  ∀ c j X, (∑ i, (probe (s i) (rows k D c j X i))^2) ≤ l

theorem via_rank {s : S → Ks} (hs : Function.Injective s) {D : S → offer} {l : ℕ}
    (hr : Rank k D l) : Energy k s D l := by
  intro c j X
  refine (ranked s hs _ ?_).trans (Nat.cast_le.mpr (hr c j X))
  intro i x
  rw [rows,abs_of_nonneg (show 0 ≤ eval k _ _ from ENNReal.toReal_nonneg)]
  exact ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one

end

end FormalProof4FHE.LWE.GSWOneCircular.PanelFamily
