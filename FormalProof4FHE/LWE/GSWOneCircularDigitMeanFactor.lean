import FormalProof4FHE.LWE.GSWOneCircularDigitMeanAverage

/-! # Table approximations by protocols, rank bounds and inner products -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.DigitMean
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block hiding probe
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open NativeDiagonal (probe energy energy_rank random_energy)
open DigitSlice (room)

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Body" => Correction.Affine.Body k
local notation "pub" => publicSamples k

local notation "Replies" => Bits (dimension k) → Correction.Affine.Body k
local notation "Card" => (Fintype.card (Bits (dimension k)) : ℝ)

local notation "Tab" => Correction.Affine.Body k → Bits (dimension k) → ℝ

/-- A real inner product with arbitrary dimension. Only the mean squared
norm of the factor on the digit side is charged. -/
def Factors (G : Tab) (L : ℝ) :=
  ∃ D : Type, ∃ _ : Fintype D, ∃ (u : (Body) → D → ℝ) (v : (Ks) → D → ℝ),
    (∀ z x, G z x = ∑ d, u z d * v x d) ∧ (∀ z, ∑ d, (u z d)^2 ≤ 1) ∧
      (𝔼 x, ∑ d, (v x d)^2) ≤ L

theorem factor_energy (G : Tab) {L : ℝ} (h : Factors k G L) (t : Replies) :
    energy (fun s ↦ G (t s)) ≤ L := by
  obtain ⟨D,inst,u,v,hg,hu,hv⟩ := h
  let a := fun s d ↦ probe s (fun x ↦ v x d)
  have hp (s : Ks) : probe s (G (t s)) = ∑ d, u (t s) d * a s d := by
    simp only [a,probe,hg,Finset.mul_sum,Finset.expect_sum_comm,Finset.mul_expect]
    exact Finset.sum_congr rfl fun d _ ↦ Finset.expect_congr rfl fun x _ ↦ mul_left_comm _ _ _
  have hb (s : Ks) : (probe s (G (t s)))^2 ≤ ∑ d, (a s d)^2 := by
    rw [hp]
    refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
    exact mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (hu _)
  unfold energy
  refine (Finset.sum_le_sum fun s _ ↦ hb s).trans (le_trans (le_of_eq ?_) hv)
  rw [Finset.sum_comm,Finset.expect_sum_comm]
  exact Finset.sum_congr rfl fun d _ ↦ by
    rw [Fintype.expect_eq_sum_div_card]
    exact NativeDiagonal.parseval (fun x ↦ v x d)

def Simple (G : Tab) (b : ℕ) :=
  NativeSparse.Random 1 b G ∨
  ((∀ z x, |G z x| ≤ 1) ∧ ∀ t : Replies, (Matrix.of (fun s ↦ G (t s))).rank ≤ 2^b) ∨
  Factors k G ((2:ℝ)^b)

theorem simple_energy (G : Tab) {b : ℕ} (h : Simple k G b) (t : Replies) :
    energy (fun s ↦ G (t s)) ≤ (2:ℝ)^b := by
  rcases h with h|⟨hu,hr⟩|h
  · exact random_energy (h.pull t id)
  · have hle := Nat.cast_le (α := ℝ) |>.mpr (hr t)
    rw [Nat.cast_pow,Nat.cast_ofNat] at hle
    exact (energy_rank _ (fun _ _ ↦ hu _ _)).trans hle
  exact factor_energy k G h t

/-- Approximation need only hold in mean over the binary digit updates.
The same error bound must work for every private row. -/
def Approx (H : Tab) (b : ℕ) (δ : ℝ) :=
  ∃ G, Simple k G b ∧ ∀ z, (𝔼 x, |H z x - G z x|) ≤ δ

theorem approx_exact (H : Tab) {b : ℕ} (h : Simple k H b) : Approx k H b 0 :=
  ⟨H,h,fun _ ↦ by simp⟩

theorem approx_unit (H : Tab) (b : ℕ) (h : ∀ z x, |H z x| ≤ 1) : Approx k H b 1 := by
  refine ⟨fun _ _ ↦ 0,Or.inr (Or.inl ⟨by simp,?_⟩),?_⟩
  · intro t
    change (0 : Matrix (Ks) (Ks) ℝ).rank ≤ _
    simp
  intro z
  simp only [sub_zero]
  exact Finset.expect_le Finset.univ_nonempty fun x _ ↦ h z x

theorem probe_stable (s : Ks) (f r : (Ks) → ℝ) :
    |probe s f| ≤ |probe s r| + 𝔼 x, |f x - r x| := by
  rw [add_comm,← sub_le_iff_le_add]
  refine (abs_sub_abs_le_abs_sub _ _).trans ?_
  rw [← NativeDiagonal.probe_linear]
  refine (Finset.abs_expect_le _ _).trans ?_
  apply Finset.expect_le_expect
  intro x _
  rw [abs_mul,NativeDiagonal.signs]
  split <;> simp

theorem stable (H : Tab) {b : ℕ} (hb : b + 2*k ≤ N) {δ : ℝ} (h : Approx k H b δ)
    (t : Replies) : (𝔼 s, |probe s (H (t s))|) ≤ (1/2:ℝ)^k + δ := by
  obtain ⟨G,hg,ht⟩ := h
  have hm : (𝔼 s, |probe s (G (t s))|)^2 ≤ ((1/2:ℝ)^k)^2 := by
    refine (HelperEntropy.square_mean Finset.univ_nonempty _).trans ?_
    simp only [Fintype.expect_eq_sum_div_card,sq_abs]
    exact (div_le_iff₀ (by positivity : 0 < Card)).mpr
      ((simple_energy k G hg t).trans (room k hb))
  refine (Finset.expect_le_expect fun s _ ↦ probe_stable k s (H (t s)) (G (t s))).trans ?_
  rw [Finset.expect_add_distrib]
  exact add_le_add (le_of_sq_le_sq hm (by positivity))
    (Finset.expect_le Finset.univ_nonempty fun _ _ ↦ ht _)

end FormalProof4FHE.LWE.GSWOneCircular.DigitMean
