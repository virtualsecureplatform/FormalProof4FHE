import FormalProof4FHE.LWE.GSWOneCircularLevelBitSecurity

/-! # Repetition bounds for inverse-polynomial signed gain -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.LevelGain
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction hiding fixed
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW

open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open TFHE.NoiseBounds
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open Tangent.Clique.Direct.Reorder.Block.Fixed Extrapolate

/-! ## Calibrating arbitrarily small positive mean-square improvement -/

section

theorem weight {t h v l p : ℝ} (hp : 0 < p) (hh : 0 < h) (hs : h ≤ p)
    (hl : 0 ≤ l) (hv : t^2 ≤ v) (he : p^2 ≤ l*(2*h*t-v)) :
    0 < t ∧ t ≤ 2*h ∧ v ≤ 2*h*t ∧ p ≤ 2*l*t := by
  have hg : 0 < 2*h*t-v :=
    pos_of_mul_pos_right (lt_of_lt_of_le (sq_pos_of_pos hp) he) hl
  have ht : 0 < t := pos_of_mul_pos_right (by nlinarith [sq_nonneg t] : 0 < 2*h*t) (by positivity)
  refine ⟨ht,le_of_mul_le_mul_right (by nlinarith : t*t ≤ 2*h*t) ht,by linarith,?_⟩
  have h₁ : v ≥ 0 := le_trans (sq_nonneg _) hv
  have h₂ : 2*h*t-v ≤ 2*p*t := by nlinarith
  apply le_of_mul_le_mul_right _ hp
  linarith only [he,mul_le_mul_of_nonneg_left h₂ hl]

theorem step {t h v p F : ℝ} {l : ℕ} (hp : 0 < p) (hh : 0 < h) (hs : h ≤ p)
    (hv : t^2 ≤ v) (he : p^2 ≤ l*(2*h*t-v)) (hF : 0 ≤ F) (h₁ : 2*F ≤ p) :
    ∃ m : ℕ, m ≤ l ∧ |(m:ℝ)*t-F| ≤ 2*h ∧ m*v ≤ 2*F*h := by
  obtain ⟨ht,hu,hv',hl⟩ := weight hp hh hs (Nat.cast_nonneg l) hv he
  let m := ⌊F / t⌋₊
  have hm : (m:ℝ)*t ≤ F := (le_div_iff₀ ht).mp (Nat.floor_le (by positivity))
  have ha : F < (m+1:ℝ)*t := (div_lt_iff₀ ht).mp (Nat.lt_floor_add_one _)
  refine ⟨m,?_,abs_le.mpr ⟨by linarith,by linarith⟩,?_⟩
  · have hx : (m:ℝ)*t ≤ l*t := by linarith
    exact_mod_cast le_of_mul_le_mul_right hx ht
  linarith only [mul_le_mul_of_nonneg_left hv' (Nat.cast_nonneg (α := ℝ) m),
    mul_le_mul_of_nonneg_left hm hh.le]

end

/-! ## A polynomial repetition budget at each requested precision -/

section
variable (k z : ℕ)
local notation "w" => width (FreeSet.index k)
local notation "p" => modulus (FreeSet.index k)
local notation "α₀" => 2^(width (FreeSet.index k)-6*z)
local notation "F" => 2^(width (FreeSet.index k)-z-2)
local notation "h₀" => ((2^(width (FreeSet.index k)-6*z):ℕ):ℝ)
local notation "P₀" => ((modulus (FreeSet.index k)):ℝ)
local notation "F₀" => ((2^(width (FreeSet.index k)-z-2):ℕ):ℝ)
local notation "L₀" => ((2^(5*z):ℕ):ℝ)

theorem weight_lt (hr : LevelAmplitude.Ready k z) : h₀ ≤ P₀ ∧ 2*F₀ ≤ P₀ := by
  have ht := hr.1
  have hp : p = 2^w := by unfold modulus; rfl
  constructor
  · exact_mod_cast (show (α₀:ℕ) ≤ p by rw [hp]; exact Nat.pow_le_pow_right (by decide) (by omega))
  exact_mod_cast (show (2:ℕ)*F ≤ p by
    rw [hp,← pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega))

theorem calibrate (hr : LevelAmplitude.Ready k z) {t v : ℝ} {l : ℕ}
    (hv : t^2 ≤ v) (he : P₀^2 ≤ l*(2*h₀*t-v)) :
    ∃ m : ℕ, m ≤ l ∧ |(m:ℝ)*t-F₀| ≤ 2*h₀ ∧ m*v ≤ L₀*h₀^2 := by
  obtain ⟨hs,hF⟩ := weight_lt k z hr
  obtain ⟨m,hm,ha,hv'⟩ := step (Nat.cast_pos.mpr (NeZero.pos p)) (by positivity) hs hv he
    (by positivity) hF
  have heq : L₀*h₀ = 4*F₀ := by exact_mod_cast LevelAmplitude.quarter k z hr
  refine ⟨m,hm,ha,hv'.trans ?_⟩
  rw [sq,← mul_assoc,heq]
  gcongr
  norm_num

def Fits (l : ℕ) := (l:ℝ)^2 * (4*P₀^2 * LevelResample.price k) ≤ h₀^2

theorem fits (c : ℕ) (Q : Polynomial ℕ) :
    ∀ᶠ i in atTop, Fits i (Query.depth c i) (Q.eval i) := by
  let R₀ := Q^2 * (4 * (Query.poly c)^12)
  filter_upwards [IntervalDepth.uniform_rate (scaled R₀ LevelResample.small) 0,
    LevelAmplitude.ready c] with i hi hr
  rw [pow_zero,one_mul] at hi
  have hh : ((R₀.eval i:ℕ):ℝ)*LevelResample.price i ≤ 1 :=
    ((le_max_left _ _).trans hi).trans (by rw [div_le_iff₀ (by positivity)]; simp)
  have hu : 2^Query.depth c i ≤ (Query.poly c).eval i := by
    have := Query.depth_upper c i
    omega
  let t := 2^(width (FreeSet.index i)-6*Query.depth c i)
  have he : modulus (FreeSet.index i) ≤ (Query.poly c).eval i ^ 6 * t := by
    refine le_trans ?_ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hu 6))
    have := hr.1
    dsimp [t]
    rw [← pow_mul,mul_comm _ 6,← pow_add,Nat.add_sub_of_le (by omega)]
    unfold modulus
    rfl
  have hp : 0 ≤ LevelResample.price i := by
    unfold LevelResample.price LevelResample.loss
    positivity
  unfold Fits
  calc
    _ ≤ ((Q.eval i:ℕ):ℝ)^2 * (4*((((Query.poly c).eval i:ℕ):ℝ)^6 * (t:ℝ))^2 *
          LevelResample.price i) := by
      have h' : (modulus (FreeSet.index i):ℝ) ≤ (((Query.poly c).eval i:ℕ):ℝ)^6*(t:ℝ) := by
        exact_mod_cast he
      gcongr
    _ = ((R₀.eval i:ℕ):ℝ)*LevelResample.price i * (t:ℝ)^2 := by
      simp only [R₀,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_ofNat]
      push_cast
      ring
    _ ≤ _ := mul_le_of_le_one_left (sq_nonneg _) hh

end

end FormalProof4FHE.LWE.GSWOneCircular.LevelGain
