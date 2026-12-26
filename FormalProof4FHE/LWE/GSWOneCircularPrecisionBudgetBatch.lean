import FormalProof4FHE.LWE.GSWOneCircularPrecisionBudgetColumn

/-! # Security from a bound on the number of mask bits read per column -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PrecisionBudget
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open NativePublic (run bump)
open NativeHalf (after applyStep)
open NativeBias (uniform_average iid_average)

open NativeHalf (loss applyTop clean whole equivariant even_of_width rotate low val_rotate)
open MaskPrecision (Blind half_shift)
open NativeParity (offset offset_run sum_body shift_diff bound)
open NativePublic (front)

/-! ## Every shift of one response in an interval-noise batch -/

section

variable {q w n m : ℕ} [NeZero q]
local notation "Q" => ZMod q
local notation "K" => Bits n
local notation "Pos" => Fin m
local notation "Raw" => BatchTranscript (ZMod q) n m
local notation "Test" => BatchTranscript (ZMod q) n m → ProbComp Bool

variable {b k L : ℕ}

open NativeWord (ones penalty penalty_large penalty_le)
open NativeParity (step_after top_mean run_range bound_nonneg)
variable (R t : ℕ)
local notation "µ" => UniformInterval.sample q R t
local notation "δ" => loss R t n
local notation "ε" => (1/2:ℝ)^k

theorem step_change (hq : q = 2^w) (hl : L < w) (j : Pos) (s : K) (hs : needed k L b ≤ (ones s).card)
    (F : Test) (hf : Thin w ((L+1)*b) j F) :
    |run µ s 0 F - run µ s 0 (applyStep R j F)| ≤ ε + δ := by
  have he := (even_of_width hq (by omega)).1
  refine (abs_sub_le _ (run µ s 0 (applyTop j F)) _).trans (add_le_add ?_ ?_)
  · rw [top_mean,show ∀ a b : ℝ, a-(a+b)/2=(a-b)/2 by intros; ring,abs_div,
      abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [compare hq hl j s F hs hf µ,show 0 ≤ ε by positivity]
  rw [abs_sub_comm]
  exact whole R he j s 0 (by simp [clean]) F t

theorem iterate (hq : q = 2^w) (hl : L < w) (j : Pos) (s : K) (hs : needed k L b ≤ (ones s).card)
    (l : ℕ) (z : Q) (hz : 2^l*z = 0) (F : Test) (hf : Thin w ((L+1)*b) j F) :
    |run µ s 0 F - run µ s 0 (after F j z)| ≤ (l:ℝ) * (2*ε + 2*δ) := by
  induction l generalizing z F with
  | zero =>
    simp only [pow_zero,one_mul] at hz
    have hh : (bump j (0:Q) : Raw) = 0 := by simp [bump]
    have ha : after F j (0:Q) = F := by funext X; simp [after,hh]
    simp [hz,ha]
  | succ l ih =>
    have hz' : 2^l*(2*z) = 0 := by rw [← mul_assoc,← pow_succ,hz]
    have hi := ih (2*z) hz' _ (hf.step hq (by omega) R)
    rw [step_after R t (even_of_width hq (by omega)).1] at hi
    have ha := step_change R t hq hl j s hs F hf
    have hb := step_change R t hq hl j s hs _ (hf.after z)
    rw [abs_sub_comm] at hb
    refine (abs_sub_le _ (run µ s 0 (applyStep R j F)) _).trans ?_
    refine (add_le_add ha (abs_sub_le _ (run µ s 0 (applyStep R j (after F j z))) _)).trans ?_
    rw [Nat.cast_succ]
    linarith

theorem one (hq : q = 2^w) (hl : L < w) (j : Pos) (s : K) (hs : needed k L b ≤ (ones s).card)
    (z : Q) (F : Test) (hf : Thin w ((L+1)*b) j F) :
    |run µ s 0 F - run µ s 0 (after F j z)| ≤ (w:ℝ) * (2*ε + 2*δ) := by
  have hh : (2:Q)^w = 0 := by
    have h : ((2^w : ℕ) : Q) = 0 := by rw [← hq,ZMod.natCast_self]
    simpa using h
  exact iterate R t hq hl j s hs w z (by rw [hh,zero_mul]) F hf

end

/-! ## All shifted columns on a uniform binary secret -/

section

variable {q w n m : ℕ} [NeZero q]
local notation "Q" => ZMod q
local notation "K" => Bits n
local notation "Pos" => Fin m
local notation "Raw" => BatchTranscript (ZMod q) n m
local notation "Test" => BatchTranscript (ZMod q) n m → ProbComp Bool

variable {b k L : ℕ}

open NativeWord (ones penalty penalty_large penalty_le)
open NativeParity (step_after top_mean run_range bound_nonneg)
variable (R t : ℕ)
local notation "µ" => UniformInterval.sample q R t
local notation "δ" => loss R t n
local notation "ε" => (1/2:ℝ)^k

theorem batch (hq : q = 2^w) (hl : L < w)
    (s : K) (Z : Raw) (F : Test) (hs : needed k L b ≤ (ones s).card)
    (hf : ∀ j, offset s Z j ≠ 0 → Thin w ((L+1)*b) j F) :
    |run µ s Z F - run µ s 0 F| ≤ bound R t n m w ε := by
  rw [abs_sub_comm,offset_run µ s Z,sum_body]
  let B := (w:ℝ)*(2*ε + 2*δ)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  suffices hh : ∀ j : Pos, |run µ s (front j.val (offset s Z)) F -
      run µ s (front (j.val+1) (offset s Z)) F| ≤ B by
    refine (Finset.sum_le_sum fun j _ ↦ hh j).trans ?_
    simp [bound,B]
  intro j
  rw [shift_diff]
  by_cases hj : offset s Z j = 0
  · have ha : after (NativePublic.shift (front j.val (offset s Z)) F) j (0:Q) =
        NativePublic.shift (front j.val (offset s Z)) F := by
      have hh : (bump j (0:Q) : Raw) = 0 := by simp [bump]
      funext X
      simp [after,hh]
    rw [hj,ha,sub_self,abs_zero]
    unfold B loss
    positivity
  · exact one R t hq hl j s hs _ _ ((hf j hj).shift _)

theorem many (hq : q = 2^w) (hl : L < w) (hu : 3*(needed k L b + k) ≤ n)
    (Z : K → Raw) (F : K → Test)
    (hf : ∀ s, needed k L b ≤ (ones s).card → ∀ j, offset s (Z s) j ≠ 0 →
      Thin w ((L+1)*b) j (F s)) :
    (𝔼 s, |run µ s (Z s) (F s) - run µ s 0 (F s)|) ≤ bound R t n m w ε + ε := by
  have he (s : K) : |run µ s (Z s) (F s) - run µ s 0 (F s)| ≤
      bound R t n m w ε + penalty (needed k L b) s := by
    by_cases hp : needed k L b ≤ (ones s).card
    · refine le_add_of_le_of_nonneg (batch R t hq hl s _ _ hp (hf s hp)) ?_
      unfold penalty
      positivity
    have hh := run_range µ s (Z s) (F s)
    have hg := run_range µ s 0 (F s)
    have ht := bound_nonneg R t n m w (by positivity : 0 ≤ ε)
    have hr := penalty_large s (le_of_not_ge hp)
    exact abs_sub_le_iff.mpr ⟨by linarith [hh.2,hg.1],by linarith [hg.2,hh.1]⟩
  refine (Finset.expect_le_expect fun s _ ↦ he s).trans ?_
  rw [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty]
  exact add_le_add le_rfl (penalty_le hu)

end

/-! ## The bit allowance on the native fresh family -/

section

open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open NativeParity (conditional Control control_of_offset)
open TFHE.NoiseBounds
variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "W" => width k
local notation "mark" => stamp (native k) (publicSamples k)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open NativePublic (run)
local notation "q" => modulus k
local notation "R" => wideRadius k
local notation "t" => retries k

local notation "rawTest" D:arg => liftObserver (native k) (dimension k) (publicSamples k) D
local notation "Hfee" => (1/2:ℝ)^k

def span (i : ℕ) := Nat.log 2 (i+1)
def quota (i : ℕ) := (i+1)^5 / 4
def limit (i : ℕ) := (span i+1)*quota i

theorem span_lt : span k < W := by
  have h : k+1 ≤ W := Nat.le_self_pow (by decide) _
  exact (Nat.log_lt_self 2 (Nat.succ_ne_zero k)).trans_le h

theorem fits (hk : 4 ≤ k) : 3*(needed k (span k) (quota k) + k) ≤ N := by
  have ht : needed k (span k) (quota k) ≤ NativeWord.words k := by
    have h : 2^(span k) ≤ k+1 := Nat.pow_log_le_self _ (by omega)
    have hh := Nat.pow_le_pow_left h 2
    have hu := Nat.mul_le_mul_left k (Nat.mul_le_mul_left 4 hh)
    have hv : 16*k ≤ (k+1)^3 := by
      nlinarith [Nat.mul_le_mul_left k (Nat.pow_le_pow_left (show 4 ≤ k+1 by omega) 2)]
    have hm : k*(4*(k+1)^2)*4 ≤ (k+1)^5 := by
      nlinarith only [Nat.mul_le_mul_right ((k+1)^2) hv]
    unfold needed quota NativeWord.words
    omega
  exact le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right ht k))
    (NativeWord.enough k (by omega))

noncomputable def charge := bound R t N M W Hfee + Hfee

theorem charge_small : negligible (fun i ↦ ENNReal.ofReal (charge i)) := by
  have hl := NativeHalf.loss_small
  have h := DiscreteGaussianTail.half_pow_negligible
  have ht := negligible_ofReal_add (negligible_ofReal_add h h) (negligible_ofReal_add hl hl)
  have hm := scaled rowPolynomial (scaled ((Polynomial.X+1)^2) ht)
  simpa only [charge,bound,Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_X,
    Polynomial.eval_one,rowPolynomial_eval,← two_mul] using! negligible_ofReal_add hm h

def Limited (D : Ks → offer) :=
  ∀ s, ∀ j, Control k j → Thin W (limit k) j (rawTest (D s))

theorem finite (hk : 4 ≤ k) (D : Ks → offer) (hd : Limited k D) :
    conditional k D ≤ charge k := by
  refine many R t (show q = 2^W by unfold modulus; rfl) (span_lt k)
    (fits k hk) mark (fun s ↦ rawTest (D s)) ?_
  exact fun s _ j hj ↦ hd s j (control_of_offset k s j hj)

/-- The observer may even be selected separately at each secret. -/
theorem conditional_secure (D : ∀ i, NativeWord.Informed i)
    (hd : ∀ᶠ i in atTop, Limited i (D i)) :
    negligible (fun i ↦ ENNReal.ofReal (conditional i (D i))) := by
  refine negligible_of_eventuallyLE ?_ charge_small
  filter_upwards [hd,eventually_ge_atTop 4] with i hi hk
  exact ENNReal.ofReal_le_ofReal (finite i hk _ hi)

theorem original (D : ∀ i, ViewObserver i)
    (hd : ∀ᶠ i in atTop, Limited i (fun _ ↦ D i)) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) :=
  negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal (NativeParity.advantage_le i (D i)))
    (conditional_secure _ hd)

end

end FormalProof4FHE.LWE.GSWOneCircular.PrecisionBudget
