import FormalProof4FHE.LWE.GSWOneCircularColumnProductsMoments

/-! # Arbitrary labels and statistical security for complete column groups -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ColumnProducts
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
open TFHE.NoiseBounds
open FreshFactors (Separate Uses draw)
open ProductLoss (Load)
open SpareEvents (centeredAt)

/-! ## Choosing a product expansion using secret labels -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Y" => Affine.Body k
local notation "Raw" => HelperEntropy.Observation k → ProbComp Bool
local notation "mid" => NativePublic.run (fresh k)
local notation "phaseOf" => Bits (dimension k) → Affine.Body k
local notation "offer" => ViewObserver k
local notation "test" => liftObserver (native k) (dimension k) (publicSamples k)

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]

variable {m d : ℕ} {B : ℝ}

variable {L : Type} [Fintype L]
local notation "types" => (Fintype.card L : ℝ)
local notation "powK" => (2:ℝ)^dimension k
local notation "midAt" s:arg v:arg F:arg => NativePublic.run (fresh k) s (0,v) F
local notation "price" m:arg d:arg B:arg => 2 * ((m:ℝ)^2 * (B * (8 * ((2:ℝ)^scale k)^d)))

noncomputable def rate (m d : ℕ) (B M : ℝ) :=
  Real.sqrt (M * (price m d B) / powK)

theorem selected (hk : 1 ≤ k) (hb : 0 ≤ B) (a : Ks → L) (F : L → Raw)
    (hf : ∀ l, Access k (F l) m d B) (V : phaseOf) :
    (𝔼 s, |centeredAt k s (V s) (F (a s))|) ≤ rate k m d B types := by
  apply Real.le_sqrt_of_sq_le
  refine (HelperEntropy.square_mean Finset.univ_nonempty _).trans ?_
  rw [Fintype.expect_eq_sum_div_card]
  simp only [sq_abs,Bits,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,
    Nat.cast_ofNat]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine le_trans (b := ∑ s, ∑ l, centeredAt k s (V s) (F l) ^ 2)
    (Finset.sum_le_sum fun s _ ↦ Finset.single_le_sum
      (f := fun l ↦ centeredAt k s (V s) (F l) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (a s))) ?_
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum fun l _ ↦ square k hk hb (hf l) V).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

theorem compare (hk : 1 ≤ k) (hb : 0 ≤ B) (a : Ks → L) (F : L → Raw)
    (hf : ∀ l, Access k (F l) m d B) (V Z : phaseOf) :
    (𝔼 s, |midAt s (V s) (F (a s)) - midAt s (Z s) (F (a s))|) ≤ 2 * rate k m d B types := by
  rw [two_mul]
  refine le_trans ?_ (add_le_add (selected k hk hb a F hf V) (selected k hk hb a F hf Z))
  rw [← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun s _ ↦ ?_
  unfold SpareEvents.centeredAt
  rw [abs_sub_comm (mid s (0,Z s) _)]
  exact abs_sub_le _ _ _

theorem constant (hk : 1 ≤ k) (hb : 0 ≤ B) {F : Raw} (hf : Access k F m d B)
    (V Z : phaseOf) :
    (𝔼 s, |midAt s (V s) F - midAt s (Z s) F|) ≤ 2 * rate k m d B 1 := by
  simpa only [Fintype.card_unit,Nat.cast_one] using
    compare k hk hb (fun _ ↦ ()) (fun _ ↦ F) (fun _ ↦ hf) V Z

theorem original (hk : 1 ≤ k) (hb : 0 ≤ B) {D : offer} (hf : Access k (test D) m d B) :
    advantage (native k) N (publicSamples k) (fresh k) D ≤ 2 * rate k m d B 1 := by
  refine (NativeHints.actual_le k D).trans ?_
  have he (s : Ks) (v : Y) : NativeHints.observeBody k D s v = midAt s v (test D) :=
    InsideRows.score_eq k s v D
  simp only [NativeHints.actualGap,NativeHints.observe_body,he]
  apply constant k hk hb hf

end

/-! ## A statistical security condition with complete mask and response access -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "offer" => ViewObserver k
local notation "test" => liftObserver (native k) (dimension k) (publicSamples k)

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]

variable {m d : ℕ} {B : ℝ}

variable {L : Type} [Fintype L]
local notation "price" m:arg d:arg B:arg => 2 * ((m:ℝ)^2 * (B * (8 * ((2:ℝ)^scale k)^d)))

def Fits (m t d b : ℕ) :=
  m ≤ 2^k ∧ b + scale k * d + 4*k + 4 ≤ t

theorem room {t b : ℕ} (hf : Fits k m t d b) :
    Real.sqrt ((price m d ((2:ℝ)^b)) / (2:ℝ)^t) ≤ (1/2:ℝ)^k := by
  obtain ⟨hm,ht⟩ := hf
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [← pow_mul (1/2:ℝ),div_pow,one_pow]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [one_mul]
  have hh : (m:ℝ) ≤ 2^k := by exact_mod_cast hm
  refine le_trans (b := (price (2^k : ℝ) d ((2:ℝ)^b)) * (2:ℝ)^(k*2)) ?_ ?_
  · gcongr
  conv_lhs =>
    lhs
    lhs
    rw [show (2:ℝ) = 2^1 from (pow_one _).symm]
  rw [show (8:ℝ) = 2^3 by norm_num,← pow_mul,← pow_mul]
  simp only [← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem close (hk : 1 ≤ k) {b : ℕ} (hl : Fits k m N d b)
    {D : offer} (hf : Access k (test D) m d ((2:ℝ)^b)) :
    advantage (native k) N (publicSamples k) (fresh k) D ≤ 2 * (1/2:ℝ)^k := by
  refine (original k hk (by positivity) hf).trans ?_
  rw [rate,one_mul]
  exact mul_le_mul_of_nonneg_left (room k hl) (by norm_num)

end

section

local notation "Adv" k:arg d:arg =>
  advantage (native k) (dimension k) (publicSamples k) (fresh k) d

def Eligible (D : ∀ i, ViewObserver i) :=
  ∀ᶠ i in atTop, ∃ m d b, Fits i m (dimension i) d b ∧
    Access i (liftObserver (native i) (dimension i) (publicSamples i) (D i)) m d ((2:ℝ)^b)

/-- No running-time bound on the observer is used. -/
theorem statistical (D : ∀ i, ViewObserver i) (ha : Eligible D) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  have hn := DiscreteGaussianTail.half_pow_negligible
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add hn hn)
  filter_upwards [eventually_ge_atTop 1,ha] with i hi hh
  obtain ⟨m,d,b,ht,hf⟩ := hh
  apply ENNReal.ofReal_le_ofReal
  rw [← two_mul]
  exact close i hi ht hf

end

end FormalProof4FHE.LWE.GSWOneCircular.ColumnProducts
