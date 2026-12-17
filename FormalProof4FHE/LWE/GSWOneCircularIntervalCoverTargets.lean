import FormalProof4FHE.LWE.GSWOneCircularIntervalCoverOuter

/-! # Fresh GSW security from an average-case public outer product algorithm -/

open OracleComp
open scoped Classical BigOperators FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.IntervalCover.Circuit.Gates.Accept.Grid
open RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Security (first second ViewObserver)
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

local notation "R" => Tensor.width

abbrev Solver := ∀ k, Algorithm (modulus k) (dimension k) (R k)
abbrev Advice := ∀ k, Box (modulus k) (dimension k)

variable (F : Solver) (P B : Polynomial ℕ)

noncomputable def square (A : Polynomial ℕ) := (2*A)*(2*A)
noncomputable def trialsPoly := square (square P)
noncomputable def span := 2*P*(2*square P) + 2
noncomputable def depth (k : ℕ) := Nat.clog 2 ((span P).eval k) + 2*IntervalCover.bits k
noncomputable def cap := (2 * span P * (2*poly)^2)^2 * (4*B)

theorem square_eval (k : ℕ) : (square P).eval k = loss (P.eval k) := by
  simp [square,loss]

theorem depth_bounds (k : ℕ) :
    2 * P.eval k * (2 * loss (P.eval k)) ≤ 2^depth P k ∧
    2^(2*depth P k) * (4 * B.eval k) ≤ (cap P B).eval k := by
  let d := (span P).eval k
  have hd : d = 2 * P.eval k * (2 * loss (P.eval k)) + 2 := by
    simp only [d,span,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,square_eval]
  have hp : 1 < d := by omega
  have hu : 2^Nat.clog 2 d ≤ 2*d := by
    have hh := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hp
    have hl := Nat.clog_pos (by decide : 1 < 2) hp
    conv_lhs => rw [← Nat.succ_pred_eq_of_pos hl,pow_succ']
    exact Nat.mul_le_mul_left _ hh.le
  constructor
  · refine le_trans (b := d) (by omega) ((Nat.le_pow_clog (by decide : 1 < 2) _).trans ?_)
    exact Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
  · simp only [cap,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_ofNat]
    rw [Nat.mul_comm 2 (depth P k),pow_mul]
    apply Nat.mul_le_mul_right
    apply Nat.pow_le_pow_left
    rw [depth,pow_add,Nat.mul_comm 2 (IntervalCover.bits k),pow_mul]
    exact Nat.mul_le_mul hu (Nat.pow_le_pow_left (factor_bounds k).2 _)

theorem eventually_depth :
    ∀ᶠ k in Filter.atTop, depth P k ≤ levelAt k ∧ scale k ^ 2 ≤ levelAt k + depth P k := by
  filter_upwards [eventually_ready,eventually_polynomial_lt (span P)] with k hk hp
  have hh : Nat.clog 2 ((span P).eval k) ≤ k :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hp.le
  have h := hk.2
  have h7 := hk.1
  unfold depth levelAt
  unfold scale at *
  have : 2*(k+1) ≤ (k+1)^2 := by nlinarith
  omega

def Efficient : Prop :=
  ∃ C : Polynomial ℕ, ∀ᶠ k in Filter.atTop, ∀ t x y,
    Has (Gates.Plan.src k (R k)) (width k)
      (fun z ↦ (F k z.1 x y t : ZMod (modulus k))) (C.eval k)

def compile (D : Advice) : Coefficients :=
  fun k M t ↦ combine (F k) (D k) M t

noncomputable def costPoly (C : Polynomial ℕ) :=
  let w := (Polynomial.X+1)^2
  let u := w*(4*w+2)
  let v := w*(2*u)
  let d := C+C+u
  d + (d+v) + u + v

theorem efficient (D : Advice) (hs : Efficient F) : SmallDigits (compile F D) := by
  obtain ⟨C,hC⟩ := hs
  refine ⟨costPoly C,?_⟩
  filter_upwards [hC] with k hk
  intro t
  simp only [costPoly,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_X,Polynomial.eval_one,Polynomial.eval_ofNat]
  exact size (F k) (D k) (show modulus k = 2^width k by unfold modulus; rfl) t (hk t)

abbrev InputAt (k : ℕ) :=
  Sampler.Mask k × (Fin (dimension k) → ZMod (modulus k)) ×
    (Fin (dimension k) → ZMod (modulus k))

def Dense (k : ℕ) :=
  Fintype.card (InputAt k) ≤ P.eval k * hits (solves (F k) (B.eval k))

def Useful (k : ℕ) (D : Box (modulus k) (dimension k)) :=
  fits (first k) (second k) (levelAt k) (depth P k) D ∧
    Fintype.card (Sampler.Mask k) ≤ (trialsPoly P).eval k *
      hits (corners (solves (F k) (B.eval k)) D)

theorem advice (hp : ∀ᶠ k in Filter.atTop, Dense F P B k) :
    ∃ D : Advice, ∀ᶠ k in Filter.atTop, Useful F P B k (D k) := by
  let D : Advice := fun k ↦ if h : ∃ z, Useful F P B k z then h.choose else ⟨0,0,0,0,0⟩
  refine ⟨D,?_⟩
  filter_upwards [hp,eventually_depth P] with k hk hd
  have h : ∃ z, Useful F P B k z := by
    simp only [Useful,trialsPoly,square_eval]
    exact rectangle _ _ hk (first k) (second k)
      (show modulus k = 2^(scale k ^ 2) by unfold modulus; rfl) hd.1 hd.2 (depth_bounds P B k).1
  simpa only [D,dite_eq_left h] using h.choose_spec

theorem transfer (D : Advice) (h : ∀ᶠ k in Filter.atTop, Useful F P B k (D k)) :
    ∀ᶠ k in Filter.atTop, 1 ≤ (((trialsPoly P).eval k : ℕ) : ℝ) *
      passRate (issue (compile F D)) k := by
  filter_upwards [h,Third.fits_eventually (cap P B)] with k hk hb
  have hs : (Finset.univ.filter (corners (solves (F k) (B.eval k)) (D k))) ⊆
      Finset.univ.filter (passes (issue (compile F D)) k) := by
    intro M hm
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Sampler.valid _ _ _).mpr ?_⟩
    refine (score_bound (F k) (D k) M hk.1 (Finset.mem_filter.mp hm).2 _).trans
      (le_trans ?_ hb)
    apply Nat.add_le_add_right
    apply Nat.mul_le_mul_right
    apply Nat.mul_le_mul_left
    have ht : 0 < R k := by
      have := dimension_ge k
      unfold Tensor.width scale
      positivity
    exact (depth_bounds P B k).2.trans ((Nat.le_mul_of_pos_left _ (by positivity)).trans
      (Nat.le_add_left _ _))
  have he := hk.2.trans (Nat.mul_le_mul_left _ (Finset.card_le_card hs))
  rw [passRate,probEvent_uniformSample,ENNReal.toReal_div,ENNReal.toReal_natCast,
    ENNReal.toReal_natCast,← mul_div_assoc,one_le_div (by positivity)]
  exact_mod_cast he

theorem circular (O : ∀ k, ViewObserver k) {C : Polynomial ℕ}
    (hl : HardAt (fun k ↦ trials (trialsPoly P) k * R k)) (hd : Small O C)
    (hs : Efficient F) (hp : ∀ᶠ k in Filter.atTop, Dense F P B k) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (noise k) (O k))) := by
  obtain ⟨D,hD⟩ := advice F P B hp
  exact circular_of_coefficients (compile F D) (trialsPoly P) O hl hd
    (transfer F P B D hD) (efficient F D hs)

end FormalProof4FHE.LWE.GSWOneCircular.IntervalCover.Circuit.Gates.Accept.Grid
