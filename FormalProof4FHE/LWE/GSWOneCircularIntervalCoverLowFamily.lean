import FormalProof4FHE.LWE.GSWOneCircularIntervalCoverLow

/-! # Polynomial public modulus for the four-call simulator -/

open OracleComp
open scoped Classical BigOperators FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.IntervalCover.Circuit.Gates.Accept.Grid.Low
open RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Security (first second ViewObserver)
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open Tensor (widthPoly width_eval)
open Tensor.Frame.Systematic (dimPoly dim_eval)
open Hint.Gram.Moment.Divisor (Masks reduce)

local notation "R" => Tensor.width
variable (P B : Polynomial ℕ)

noncomputable def allowance :=
  let t := Polynomial.X + 1
  widthPoly * widthPoly * cap P B * (t^4*t^4) + (1+dimPoly) + span P + 2

theorem allowance_eval (k : ℕ) :
    (allowance P B).eval k =
      R k * R k * (cap P B).eval k * (narrowPrecision k * narrowPrecision k) +
        (1+dimension k) + (span P).eval k + 2 := by
  simp only [allowance, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X,Polynomial.eval_one,Polynomial.eval_ofNat,width_eval,dim_eval]
  rfl

noncomputable def extra (k : ℕ) := Nat.clog 2 ((allowance P B).eval k)
noncomputable def len (k : ℕ) := min (width k) (4*IntervalCover.bits k + extra P B k)
noncomputable def divisor (k : ℕ) := 2^len P B k
noncomputable def exponent (k : ℕ) := len P B k - 2*IntervalCover.bits k

instance (k : ℕ) : NeZero (divisor P B k) := ⟨by unfold divisor; positivity⟩

theorem divides (k : ℕ) : divisor P B k ∣ modulus k := by
  unfold divisor modulus
  exact pow_dvd_pow 2 (min_le_left _ _)

theorem polynomial (k : ℕ) :
    divisor P B k ≤ ((2*poly)^4 * (2 * allowance P B)).eval k := by
  refine (Nat.pow_le_pow_right (by decide : 0 < 2) (min_le_right _ _)).trans ?_
  rw [pow_add,Nat.mul_comm 4,pow_mul,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_mul,Polynomial.eval_ofNat]
  apply Nat.mul_le_mul (Nat.pow_le_pow_left (factor_bounds k).2 _)
  have hp : 1 < (allowance P B).eval k := by rw [allowance_eval]; omega
  have hh := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hp
  have hl := Nat.clog_pos (by decide : 1 < 2) hp
  unfold extra
  conv_lhs => rw [← Nat.succ_pred_eq_of_pos hl,pow_succ']
  exact Nat.mul_le_mul_left _ hh.le

structure Good (k : ℕ) : Prop where
  lower : depth P k ≤ exponent P B k
  upper : len P B k ≤ exponent P B k + depth P k
  target : modulus k / divisor P B k * 2^exponent P B k = 2^levelAt k
  budget : modulus k / divisor P B k *
    (R k * R k * (2^(2*depth P k) * (4*B.eval k)) * (narrowPrecision k * narrowPrecision k)
      + (1+dimension k)) ≤ precision k

set_option maxHeartbeats 500000 in
theorem eventual : ∀ᶠ k in Filter.atTop, Good P B k := by
  filter_upwards [eventually_ready,eventually_polynomial_lt (allowance P B)] with k hk hp
  have h₁ : extra P B k ≤ k := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hp.le
  have h₂ : Nat.clog 2 ((span P).eval k) ≤ extra P B k :=
    Nat.clog_mono_right 2 (by rw [allowance_eval]; omega)
  have hw : 4 * IntervalCover.bits k + extra P B k ≤ width k := by
    have h := hk.2
    have h7 := hk.1
    unfold width
    unfold scale at *
    nlinarith
  have hl : len P B k = 4 * IntervalCover.bits k + extra P B k := min_eq_right hw
  have hf : modulus k / divisor P B k = 2^(width k - len P B k) := by
    apply Nat.div_eq_of_eq_mul_left (NeZero.pos _)
    rw [show modulus k = 2^width k by unfold modulus; rfl,divisor,
      ← pow_add,Nat.sub_add_cancel (show len P B k ≤ width k from min_le_left _ _)]
  constructor
  · unfold depth exponent
    omega
  · unfold depth exponent
    omega
  · rw [hf,← pow_add]
    unfold levelAt exponent
    apply congrArg (fun t : ℕ ↦ (2:ℕ)^t)
    unfold width at *
    omega
  · have hb := Nat.le_pow_clog (by decide : 1 < 2) ((allowance P B).eval k)
    change (allowance P B).eval k ≤ 2^extra P B k at hb
    rw [allowance_eval] at hb
    refine le_trans (b := modulus k / divisor P B k * 2^extra P B k)
      (Nat.mul_le_mul_left _ ?_) ?_
    · refine le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (depth_bounds P B k).2)) _) ?_
      omega
    rw [hf,← pow_add]
    unfold precision
    apply Nat.pow_le_pow_right (by decide)
    unfold width at *
    omega

abbrev Routine := ∀ k, Grid.Algorithm (divisor P B k) (dimension k) (R k)
abbrev Choice := ∀ k, Box (divisor P B k) (dimension k)
abbrev Mat (k : ℕ) := Masks (divisor P B k) (dimension k) (R k)
abbrev Col (k : ℕ) := Fin (dimension k) → ZMod (divisor P B k)
variable (F : Routine P B)

def Dense (k : ℕ) :=
  Fintype.card (Mat P B k × Col P B k × Col P B k) ≤
    P.eval k * hits (solves (F k) (B.eval k))

def Useful (k : ℕ) (D : Box (divisor P B k) (dimension k)) :=
  fits (first k) (second k) (exponent P B k) (depth P k) D ∧
    Fintype.card (Mat P B k) ≤ (trialsPoly P).eval k *
      hits (corners (solves (F k) (B.eval k)) D)

theorem advice (hp : ∀ᶠ k in Filter.atTop, Dense P B F k) :
    ∃ D : Choice P B, ∀ᶠ k in Filter.atTop, Useful P B F k (D k) := by
  let D : Choice P B := fun k ↦
    if h : ∃ z, Useful P B F k z then h.choose else ⟨0,0,0,0,0⟩
  refine ⟨D,?_⟩
  filter_upwards [hp,eventual P B] with k hk hd
  have h : ∃ z, Useful P B F k z := by
    simp only [Useful,trialsPoly,square_eval]
    exact rectangle _ _ hk (first k) (second k)
      (show divisor P B k = 2^len P B k from rfl) hd.lower hd.upper (depth_bounds P B k).1
  simpa only [D,dite_eq_left h] using h.choose_spec

noncomputable def compile (D : Choice P B) : Coefficients :=
  fun k M ↦ output (divides P B k) (F k) (D k) M

theorem transfer (D : Choice P B) (h : ∀ᶠ k in Filter.atTop, Useful P B F k (D k)) :
    ∀ᶠ k in Filter.atTop, 1 ≤ (((trialsPoly P).eval k : ℕ) : ℝ) *
      passRate (issue (compile P B F D)) k := by
  filter_upwards [h,eventual P B] with k hk hb
  refine (frequency (divides P B k) (F k) (D k) hk.2).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  unfold passRate
  apply ENNReal.toReal_mono probEvent_ne_top
  apply probEvent_mono
  intro M _ hm
  apply (Sampler.valid _ _ _).mpr
  rw [← hb.target]
  exact (score_le (divides P B k) (F k) (D k) M hk.1 hm _).trans hb.budget

def Efficient : Prop :=
  ∃ C : Polynomial ℕ, ∀ᶠ k in Filter.atTop, ∀ t x y,
    Has (batch (divisor P B k) (dimension k) (R k) (len P B k)) (len P B k)
      (fun z ↦ (F k z.1 x y t : ZMod (divisor P B k))) (C.eval k)

noncomputable def circuitPoly (C : Polynomial ℕ) :=
  let w := (Polynomial.X+1)^2
  let u := w*(4*w+2)
  w*(w*(costPoly C+0+1)+u)+w*(2*u)

theorem lift_le {w l c : ℕ} (hl : l ≤ w) :
    liftCost w l c ≤ liftCost w w c := by
  unfold liftCost extendCost cost scaleCost adder
  dsimp only
  gcongr

theorem efficient (D : Choice P B) (hs : Efficient P B F) :
    SmallDigits (compile P B F D) := by
  obtain ⟨C,hC⟩ := hs
  refine ⟨circuitPoly C,?_⟩
  filter_upwards [hC] with k hk
  intro t
  have hl : len P B k ≤ width k := min_le_left _ _
  have he : (circuitPoly C).eval k = liftCost (width k) (width k) (C.eval k) := by
    simp only [circuitPoly,costPoly,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
      Polynomial.eval_X,Polynomial.eval_one,Polynomial.eval_zero,Polynomial.eval_ofNat]
    rfl
  rw [he]
  exact (circuit (divides P B k) (F k) (D k)
    (show modulus k = 2^width k by unfold modulus; rfl) rfl hl t (hk t)).budget (lift_le hl)

theorem circular (O : ∀ k, ViewObserver k) {C : Polynomial ℕ}
    (hl : HardAt (fun k ↦ trials (trialsPoly P) k * R k)) (hd : Small O C)
    (hs : Efficient P B F) (hp : ∀ᶠ k in Filter.atTop, Dense P B F k) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (noise k) (O k))) := by
  obtain ⟨D,hD⟩ := advice P B F hp
  exact circular_of_coefficients (compile P B F D) (trialsPoly P) O hl hd
    (transfer P B F D hD) (efficient P B F D hs)

end FormalProof4FHE.LWE.GSWOneCircular.IntervalCover.Circuit.Gates.Accept.Grid.Low
