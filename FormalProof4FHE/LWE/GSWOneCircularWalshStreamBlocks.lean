import FormalProof4FHE.LWE.GSWOneCircularWalshWindowAverage

/-! # A uniform correlation bound for adaptive blocks of bits -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.WalshStream

open Prediction
open Parity (combine)
open WalshProduct (signal comparison reserve height portion Ready row row_pay
  family ready exponent product_mean projection_le)

open OracleComp BoundedMoment
open scoped FormalProof4FHE ENNReal

open Filter Finset WalshWindow

/-! ## Orientation blocks with arbitrary state updates -/

section

variable {n m w h u : ℕ}
local notation "K" => Bits n
local notation "Fn" => Bits n → ℝ
local notation "Phases" => Fin n → ℂ

/-- Reveal arbitrarily chosen blocks, retaining at most w possible outcomes
of each. Later blocks, orders and mixing weights may depend on all earlier
outcomes. The final incomplete block has no restriction beyond boundedness. -/
inductive Blocks (w m : ℕ) : {n : ℕ} → (Bits n → ℝ) → Prop where
  | last {n : ℕ} {f : Bits n → ℝ} (hn : n < m) (hf : ∀ s, |f s| ≤ 1) : Blocks w m f
  | step {n : ℕ} {I : Type} [Fintype I] (σ : Bits m → I) (g : I → Bits n → ℝ)
      (hi : Fintype.card I ≤ w) (hg : ∀ i, Blocks w m (g i)) :
      Blocks w m (n := m+n)
        (fun s ↦ g (σ (s ∘ Fin.castAdd n)) (s ∘ Fin.natAdd m))
  | order {n : ℕ} {f : Bits n → ℝ} (π : Equiv.Perm (Fin n)) (hf : Blocks w m f) :
      Blocks w m (n := n) (fun s ↦ f (s ∘ π))
  | mix {n : ℕ} {I : Type} [Fintype I] (p : I → ℝ) (g : I → Bits n → ℝ)
      (hp : ∀ i, 0 ≤ p i) (ht : (∑ i, p i) = 1) (hg : ∀ i, Blocks w m (g i)) :
      Blocks w m (n := n) (fun s ↦ ∑ i, p i * g i s)

theorem Blocks.translate {f : Fn} (h : Blocks w m f) (u : K) :
    Blocks w m (fun s ↦ f (combine u s)) := by
  induction h with
  | last hn hf => exact .last hn fun _ ↦ hf _
  | @step n I _ σ g hi hg ih =>
    exact .step (fun t ↦ σ (combine (u ∘ Fin.castAdd n) t))
      (fun i s ↦ g i (combine (u ∘ Fin.natAdd m) s)) hi fun i ↦ ih i _
  | order π _ ih => exact .order π (ih (u ∘ π))
  | mix p g hp ht _ ih => exact .mix p (fun i s ↦ g i (combine u s)) hp ht fun i ↦ ih i u

noncomputable def corr (z : Phases) (f : Fn) := 𝔼 s, (f s:ℂ) * phase z s

theorem split (z : Fin (m+n) → ℂ) (f : Bits (m+n) → ℝ) :
    corr z f = 𝔼 t, phase (z ∘ Fin.castAdd n) t *
      corr (z ∘ Fin.natAdd m) (fun s ↦ f (Fin.append t s)) := by
  unfold corr
  rw [← Fintype.expect_equiv (Fin.appendEquiv m n)
    (fun ts : Bits m × Bits n ↦ (f (Fin.append ts.1 ts.2):ℂ) * phase z (Fin.append ts.1 ts.2))
    _ (fun _ ↦ rfl),← Finset.univ_product_univ,Finset.expect_product]
  apply Finset.expect_congr rfl
  intro t _
  rw [Finset.mul_expect]
  apply Finset.expect_congr rfl
  intro s _
  rw [phase,Fin.prod_univ_add]
  simp only [phase,Fin.append_left,Fin.append_right,Function.comp_apply]
  ring

theorem order (z : Phases) (π : Equiv.Perm (Fin n)) (f : Fn) :
    corr z (fun s ↦ f (s ∘ π)) = corr (z ∘ π) f := by
  apply Fintype.expect_equiv (π.symm.arrowCongr (Equiv.refl Bool))
  intro s
  have he : π.symm.arrowCongr (Equiv.refl Bool) s = s ∘ π := rfl
  simp only [he,phase,Function.comp_apply]
  exact congrArg (_ * ·) (Fintype.prod_equiv π.symm _ _ (fun i ↦ by simp))

end

/-! ## A product bound independent of the order chosen after each block -/

section

variable {n m w h : ℕ} {S : Type} [Fintype S] {G : Type} [AddCommGroup G] [Fintype G]
local notation "K" => Bits n
local notation "Fn" => Bits n → ℝ
local notation "Phases" => Fin n → ℂ
local notation "Dual" => AddChar G ℂ
local notation "Rows" => Fin n → G

noncomputable def cap (w m : ℕ) (z : Phases) :=
  (1-saving w)^(n/m) * ∏ i, factor w m (z i)

theorem cap_nonneg (hw : 0 < w) (m : ℕ) (z : Phases) : 0 ≤ cap w m z :=
  mul_nonneg (pow_nonneg (by linarith only [saving_le hw]) _)
    (prod_nonneg fun _ _ ↦ factor_nonneg hw _ _)

theorem cap_split (w : ℕ) (hm : 0 < m) (z : Fin (m+n) → ℂ) :
    cap w m z = ((1-saving w) * ∏ i : Fin m, factor w m (z (Fin.castAdd n i))) *
      cap w m (z ∘ Fin.natAdd m) := by
  unfold cap
  rw [Nat.add_div_left _ hm,pow_succ,Fin.prod_univ_add]
  simp only [Function.comp_apply]
  ring

theorem last (hw : 0 < w) (hn : n < m) (z : Phases) (hz : ∀ i, ‖z i‖ = 1)
    (f : Fn) (hf : ∀ s, |f s| ≤ 1) : ‖corr z f‖ ≤ cap w m z := by
  have hu : ‖corr z f‖ ≤ 1 := by
    rw [corr,Fintype.expect_eq_sum_div_card,norm_div,Complex.norm_natCast]
    rw [div_le_iff₀ (by positivity),one_mul]
    refine (norm_sum_le _ _).trans ?_
    have h (s : K) : ‖(f s:ℂ) * phase z s‖ ≤ 1 := by
      rw [norm_mul,phase_unit z hz,mul_one,Complex.norm_real,Real.norm_eq_abs]
      exact hf s
    simpa using sum_le_sum (s := univ) (fun s _ ↦ h s)
  rw [cap,Nat.div_eq_of_lt hn,pow_zero,one_mul]
  exact hu.trans (one_le_prod₀ fun _ _ ↦ factor_one hw _ _)

omit [Fintype S] in
theorem step_eq (z : Fin (m+n) → ℂ) (σ : Bits m → S) (g : S → Bits n → ℝ) :
    corr z (fun s ↦ g (σ (s ∘ Fin.castAdd n)) (s ∘ Fin.natAdd m)) =
      𝔼 t, phase (z ∘ Fin.castAdd n) t * corr (z ∘ Fin.natAdd m) (g (σ t)) := by
  rw [split]
  have hl (x : Bits m) (y : Bits n) : Fin.append x y ∘ Fin.castAdd n = x :=
    funext (Fin.append_left _ _)
  have hr (x : Bits m) (y : Bits n) : Fin.append x y ∘ Fin.natAdd m = y :=
    funext (Fin.append_right _ _)
  simp only [hl,hr]

theorem mix (z : Phases) (p : S → ℝ) (g : S → Bits n → ℝ)
    (hp : ∀ i, 0 ≤ p i) (ht : (∑ i, p i) = 1) {B : ℝ}
    (hb : ∀ i, ‖corr z (g i)‖ ≤ B) :
    ‖corr z (fun s ↦ ∑ i, p i * g i s)‖ ≤ B := by
  have hm : corr z (fun s ↦ ∑ i, p i * g i s) = ∑ i, (p i:ℂ)*corr z (g i) := by
    simp only [corr,Complex.ofReal_sum,Complex.ofReal_mul,Finset.sum_mul,mul_assoc,
      Finset.expect_sum_comm,← Finset.mul_expect]
  rw [hm]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i, p i * B := by
      refine sum_le_sum fun i _ ↦ ?_
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hp i)]
      exact mul_le_mul_of_nonneg_left (hb i) (hp i)
    _ = _ := by rw [← sum_mul,ht,one_mul]

theorem Blocks.bound (hw : 0 < w) (hm : 0 < m) {f : Fn} (h : Blocks w m f)
    (z : Phases) (hz : ∀ i, ‖z i‖ = 1) : ‖corr z f‖ ≤ cap w m z := by
  induction h with
  | last hn hf => exact WalshStream.last hw hn z hz _ hf
  | @step n I _ σ g hi _ ih =>
    rw [step_eq,cap_split w hm]
    exact block hw hm _ (fun i ↦ hz _) σ hi (cap_nonneg hw _ _)
      (fun i ↦ corr (z ∘ Fin.natAdd m) (g i)) (fun i ↦ ih i _ (fun _ ↦ hz _))
  | @order n f π _ ih =>
    rw [WalshStream.order]
    exact (ih _ (fun i ↦ hz (π i))).trans_eq (congrArg ((1-saving w)^(n/m) * ·)
      (Equiv.prod_comp π (fun i ↦ factor w m (z i))))
  | mix p g hp ht _ ih => exact WalshStream.mix _ p g hp ht (fun i ↦ ih i _ hz)

theorem Blocks.signal_bound (hw : 0 < w) (hm : 0 < m) {f : Fn} (h : Blocks w m f)
    (χ : Dual) (T : Rows) : ‖signal χ T f‖ ≤ cap w m (χ ∘ T) := by
  have he : signal χ T f = corr (χ ∘ T) f := by
    simp only [signal,corr,phase,WalshProduct.subset_product,Function.comp_apply]
  rw [he]
  exact h.bound hw hm _ fun _ ↦ χ.norm_apply _

end

end FormalProof4FHE.LWE.GSWOneCircular.WalshStream
