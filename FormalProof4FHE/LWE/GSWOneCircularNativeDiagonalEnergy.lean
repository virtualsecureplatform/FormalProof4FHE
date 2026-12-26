import FormalProof4FHE.LWE.GSWOneCircularNativeWindowQuestions

/-! # Diagonal Walsh energy for a single public mask column -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeDiagonal
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open Extrapolate (score)
open Mini.Remix (atRoot smaller)
open NativeBias (uniform_average iid_average)
open NativeSpan (mass applyRow matrix_kernel)
open NativeMeasure (adjust countAt parity applyBit law)
open LeftoverHash (binarySubsetSum)
open TFHE.NoiseBounds
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)

/-! ## The diagonal of a Walsh transform of a response table -/

section

variable {n : ℕ}
local notation "Bs" => Bits n
local notation "wave" u:arg v:arg => (Parity.walsh u v : ℝ)
local notation "Card" => (Fintype.card (Bits n) : ℝ)
local notation "Rect" => Bits n → Bits n → ℝ

theorem signs (s x : Bs) : wave s x = if parity x s then -1 else 1 := by
  have he : wave s x = (-1:ℝ)^countAt x s := by
    simp only [Parity.walsh,Int.cast_prod,countAt,← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_congr rfl
    intro i _
    cases s i <;> cases x i <;> simp [Parity.bitSign]
  rw [he]
  let u := countAt x s
  have hu : (-1:ℝ)^u = (-1:ℝ)^(u%2) := by
    calc
      _ = (-1:ℝ)^(u%2+2*(u/2)) := by rw [Nat.mod_add_div]
      _ = _ := by rw [pow_add,pow_mul]; norm_num
  rw [hu]
  change (-1:ℝ)^(u%2) = if decide (u%2 = 1) then -1 else 1
  rcases Nat.mod_two_eq_zero_or_one u with h|h <;> simp [h]

noncomputable def probe (s : Bs) (f : Bs → ℝ) := 𝔼 x, wave s x * f x

noncomputable def energy (F : Rect) := ∑ s, (probe s (F s))^2

theorem parseval (f : Bs → ℝ) :
    (∑ s, (probe s f)^2) = (∑ x, (f x)^2) / Card := by
  simpa only [probe,Fintype.expect_eq_sum_div_card] using SearchFiber.parseval f

theorem probe_linear (s : Bs) (f h : Bs → ℝ) :
    probe s (fun x ↦ f x - h x) = probe s f - probe s h := by
  simp only [probe,mul_sub,Finset.expect_sub_distrib]

theorem coefficient_eq (s : Bs) (f : Bs → Bool → ℝ) :
    probe s (fun x ↦ f x false - f x true) =
      (𝔼 x, f x (parity x s)) - 𝔼 x, f x (!(parity x s)) := by
  rw [probe,← Finset.expect_sub_distrib]
  apply Finset.expect_congr rfl
  intro x _
  rw [signs]
  cases parity x s <;> simp

end

/-! ## Rank and disclosure bounds on the diagonal energy -/

section

variable {n : ℕ}
local notation "Bs" => Bits n
local notation "Card" => (Fintype.card (Bits n) : ℝ)
local notation "Rect" => Bits n → Bits n → ℝ

theorem project (s : Bs) (f : Bs → ℝ) (K : Rect) (h : ∀ x, f x = applyRow K x f) :
    probe s f = ∑ y, probe s (fun x ↦ K x y) * f y := by
  conv_lhs =>
    rw [probe]
    arg 2; ext x
    rw [h x]
  simp only [probe,applyRow,Finset.mul_sum,Finset.expect_sum_comm,Finset.expect_mul,mul_assoc]

theorem one_row (s : Bs) (f : Bs → ℝ) (hf : ∀ x, |f x| ≤ 1)
    (K : Rect) (h : ∀ x, f x = applyRow K x f) :
    (probe s f)^2 ≤ (∑ y, (probe s (fun x ↦ K x y))^2) * Card := by
  rw [project s f K h]
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  calc
    _ ≤ ∑ _ : Bs, (1:ℝ)^2 := Finset.sum_le_sum (fun x _ ↦ by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hf x) _)
    _ = _ := by simp

theorem energy_rank (F : Rect) (hb : ∀ s x, |F s x| ≤ 1) :
    energy F ≤ (Matrix.of F).rank := by
  obtain ⟨K,hK,h⟩ := matrix_kernel (Matrix.of F)
  rw [energy,← hK]
  refine (Finset.sum_le_sum (s := Finset.univ) fun s _ ↦ one_row s (F s) (hb s) K (h s)).trans ?_
  rw [← Finset.sum_mul,Finset.sum_comm]
  simp only [parseval,← Finset.sum_div,div_mul_cancel₀ _ (by positivity : Card ≠ 0)]
  rw [Finset.sum_comm]
  exact le_rfl

theorem energy_sub (F H : Rect) :
    energy (fun s x ↦ F s x - H s x) ≤ 2 * (energy F + energy H) := by
  simp only [energy,probe_linear,← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro s _
  nlinarith [sq_nonneg (probe s (F s) + probe s (H s))]

theorem energy_disclose {I : Type} [Fintype I] (F : I → Bs → ℝ) (L : Bs → I)
    (hf : ∀ i x, |F i x| ≤ 1) : energy (F ∘ L) ≤ Fintype.card I := by
  calc
    _ ≤ ∑ s, ∑ i : I, (probe s (F i))^2 :=
      Finset.sum_le_sum fun s _ ↦ Finset.single_le_sum (f := fun i ↦ (probe s (F i))^2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (L s))
    _ = ∑ i : I, 𝔼 x, F i x ^ 2 := by
      rw [Finset.sum_comm]
      simp only [parseval,Fintype.expect_eq_sum_div_card]
    _ ≤ ∑ _ : I, (1:ℝ)^2 := by
      refine Finset.sum_le_sum fun i _ ↦ Finset.expect_le Finset.univ_nonempty fun x _ ↦ ?_
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hf i x) _
    _ = _ := by simp

theorem energy_mean {I : Type} [Fintype I] [Nonempty I] (F : I → Rect) {L : ℝ}
    (h : ∀ i, energy (F i) ≤ L) :
    energy (fun s x ↦ 𝔼 i, F i s x) ≤ L := by
  have he (s : Bs) : probe s (fun x ↦ 𝔼 i, F i s x) = 𝔼 i, probe s (F i s) := by
    simp only [probe,Finset.mul_expect]
    rw [Finset.expect_comm]
  simp only [energy,he]
  refine (Finset.sum_le_sum (s := Finset.univ) (fun s _ ↦
    HelperEntropy.square_mean Finset.univ_nonempty (fun i ↦ probe s (F i s)))).trans ?_
  rw [← Finset.expect_sum_comm]
  exact Finset.expect_le Finset.univ_nonempty fun i _ ↦ h i

end

/-! ## One public mask against the genuine GSW stamps -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "offer" => ViewObserver k
local notation "mark" => stamp (native k) (publicSamples k)

local notation "im" => HelperEntropy.Image k
local notation "stage" => HelperEntropy.Image k → HelperEntropy.Observation k
local notation "budget" => NativeHints.budget k
local notation "loss" => NativeHints.loss k

local notation "Cube" => Bits (dimension k) → Bits (dimension k) → ℝ
local notation "Room" => (k+1)^5 ≤ HelperEntropy.remaining k
open NativeBias (mean_uniform mean_law)

/-- Change the high mask bits of one public sample by x and its
high response bit by b. The message s affects only the GSW stamp. -/
noncomputable def answer (d : offer) (X : Obs) (s x : Ks) (b : Bool) :=
  Pr[= true | d (save (X + (mark s + adjust k x b)))].toReal

noncomputable def table (d : offer) (X : Obs) : Cube :=
  fun s x ↦ answer k d X s x false - answer k d X s x true

noncomputable def rate (d : offer) (X : Obs) (s : Ks) (b : Bool) :=
  𝔼 x, answer k d X s x (if b then !(parity x s) else parity x s)

theorem answer_range (d : offer) (X : Obs) (s x : Ks) (b : Bool) :
    answer k d X s x b ∈ Set.Icc (0:ℝ) 1 :=
  ⟨ENNReal.toReal_nonneg,ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one⟩

theorem table_unit (d : offer) (X : Obs) (s x : Ks) : |table k d X s x| ≤ 1 := by
  have h := answer_range k d X s x
  exact abs_sub_le_iff.mpr ⟨by linarith [(h false).2,(h true).1],
    by linarith [(h true).2,(h false).1]⟩

theorem rate_eq (d : offer) (X : Obs) (s : Ks) :
    rate k d X s false - rate k d X s true = probe s (table k d X s) := by
  simp only [rate,Bool.false_eq_true,ite_false,ite_true]
  exact (coefficient_eq s (answer k d X s)).symm

def Fits (d : offer) := ∀ X, energy (table k d X) ≤ budget

theorem selected (hs : Room) (d : offer) (h : Fits k d) (X : stage) (L : Ks → im) :
    (𝔼 s, |rate k d (X (L s)) s false - rate k d (X (L s)) s true|) ≤ loss := by
  simp_rw [rate_eq]
  apply Real.le_sqrt_of_sq_le
  refine (HelperEntropy.square_mean Finset.univ_nonempty _).trans ?_
  rw [Fintype.expect_eq_sum_div_card]
  simp only [sq_abs,Bits,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,
    Nat.cast_ofNat]
  refine le_trans ?_ (NativeHints.budget_le k hs)
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ ≤ ∑ s, ∑ z, (probe s (table k d (X z) s))^2 :=
        Finset.sum_le_sum fun s _ ↦ Finset.single_le_sum
          (f := fun z ↦ (probe s (table k d (X z) s))^2) (fun _ _ ↦ sq_nonneg _)
          (Finset.mem_univ (L s))
    _ = ∑ z, energy (table k d (X z)) := Finset.sum_comm
    _ ≤ ∑ _ : im, (budget:ℝ) := Finset.sum_le_sum fun z _ ↦ h _
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_comm]

theorem fits_rank (d : offer) (h : ∀ X, (Matrix.of (table k d X)).rank ≤ budget) :
    Fits k d := fun X ↦ (energy_rank _ (table_unit k d X)).trans (Nat.cast_le.mpr (h X))

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeDiagonal
