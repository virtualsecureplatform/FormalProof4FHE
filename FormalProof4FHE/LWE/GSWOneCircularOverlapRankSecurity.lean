import FormalProof4FHE.LWE.GSWOneCircularOverlapRankEstimate

/-! # Security from approximation of the subset responses by a matrix of smaller rank -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.OverlapRank
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction hiding fixed
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open IntervalCover (noise)
open DigitSlice (Observers)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FreeSet (aux)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open HiddenRow (trial)
open SubsetRows (delta loss response)

/-! ## Quantitative bounds in the original stored game -/

section

variable (k : ℕ)
local notation "B" => narrowPrecision (FreeSet.index k)
local notation "v" => 2^(width (FreeSet.index k)/3)
local notation "offer" => ViewObserver k
local notation "adv" => GSWOneCircular.advantage (native k) (dimension k) (publicSamples k)
  (IntervalCover.noise k)
local notation "d" => aux k
local notation "Ks" => Bits (aux k)
local notation "Mat" => Matrix (IntervalTriangle.Table k) (Bits (aux k)) ℝ
local notation "sz" => (Fintype.card (Bits (aux k)) : ℝ)

noncomputable def matrix (F : offer) : Mat := Matrix.of (response k F)

noncomputable def gap (F : offer) (A : Mat) := error (fun s ↦ trial k s 0) A (matrix k F)

def Short (A : Mat) (l : ℕ) := 2^d ≤ l * (2^d - A.rank)

def Fits (F : offer) (l : ℕ) (ε : ℝ) := ∃ A, Short k A l ∧ gap k F A ≤ ε

theorem exact_fit (F : offer) (l : ℕ) (h : Short k (matrix k F) l) : Fits k F l 0 := by
  refine ⟨_,h,?_⟩
  simp only [gap,error,sub_self,sq,zero_mul,expectation_const,Finset.expect_const
    Finset.univ_nonempty,le_refl]

theorem fraction (A : Mat) (l : ℕ) (h : Short k A l) :
    1 ≤ (l:ℝ)*((sz - A.rank)/sz) := by
  have hn : Fintype.card (Ks) = 2^d := by
    simp only [Bits,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
  rw [← mul_div_assoc,le_div_iff₀ (by positivity),one_mul,← Nat.cast_sub A.rank_le_card_width,
    ← Nat.cast_mul,Nat.cast_le,hn]
  exact h

theorem spectral (hv : B ≤ v) (F : offer) (A : Mat) :
    (sz - A.rank)/sz*(delta k F)^2 ≤ 2 * (gap k F A + loss k) :=
  approximate A (matrix k F) (fun s ↦ trial k s 0) (delta k F) (loss k)
    (SubsetRows.square k hv F)

theorem finite (hv : B ≤ v) (F : offer) {l : ℕ} {ε : ℝ} (h : Fits k F l ε) :
    (adv F)^2 ≤ 8*(l:ℝ)*(ε + loss k) := by
  obtain ⟨A,ha,he⟩ := h
  have hb := spectral k hv F A
  have hx := fraction k A l ha
  have hi : (delta k F)^2 ≤ (l:ℝ)*(2*(ε + loss k)) := by
    calc
      _ ≤ (l:ℝ)*((sz - A.rank)/sz)*(delta k F)^2 :=
        le_mul_of_one_le_left (sq_nonneg _) hx
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (hb.trans (mul_le_mul_of_nonneg_left (add_le_add he le_rfl) (by norm_num)))
          (Nat.cast_nonneg l)
  rw [SubsetRows.advantage,mul_pow,sq_abs]
  linarith

end

/-! ## Security from a common approximation missing an inverse polynomial fraction of the rank -/

section

theorem secure (F : Observers) (P : Polynomial ℕ) {ε : ℕ → ℝ}
    (he : negligible (fun i ↦ ENNReal.ofReal (ε i)))
    (h : ∀ᶠ i in atTop, Fits i (F i) (P.eval i) (ε i)) : DigitSlice.Secure noise F := by
  apply SearchFiber.decay_of_square _ (fun _ ↦ abs_nonneg _)
  refine negligible_of_eventuallyLE ?_ (scaled (8*P)
    (negligible_ofReal_add he SubsetRows.small_loss))
  filter_upwards [h,IntervalTriangle.enough] with i hi hv
  rw [Polynomial.eval_mul,Polynomial.eval_ofNat,Nat.cast_mul,Nat.cast_ofNat]
  exact ENNReal.ofReal_le_ofReal (finite i hv (F i) hi)

theorem short (F : Observers) (P : Polynomial ℕ)
    (h : ∀ᶠ i in atTop, Short i (matrix i (F i)) (P.eval i)) : DigitSlice.Secure noise F := by
  refine secure F P (ε := fun _ ↦ 0) ?_ (h.mono fun i hi ↦ exact_fit i _ _ hi)
  simp only [ENNReal.ofReal_zero]
  exact negligible_zero

theorem family :
    Operational.Reusable noise ∧
      ∀ (F : Observers) (P : Polynomial ℕ),
        (∀ᶠ i in atTop, Short i (matrix i (F i)) (P.eval i)) → DigitSlice.Secure noise F :=
  ⟨Operational.interval_correct,short⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.OverlapRank
