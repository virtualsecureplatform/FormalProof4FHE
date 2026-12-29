import FormalProof4FHE.LWE.GSWOneCircularPhaseContinuitySecurity

/-! # Trading the cutoff for a shorter pair response -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.RoundTriangle
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open TFHE.NoiseBounds
open Mini.Remix (atRoot smaller)
open NativeTriangle (DimFamily)
open Recycle (rows encode)

open Tangent.Clique.Direct.Flip.Original (size size_eq)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open GSWQuadraticPreimageGSW

open Mini.Remix (square_bound)
open NativeBias (uniform_average)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

/-! ## Charging the highest levels at the new cutoff -/

section

def tail (k : ℕ) := Nat.sqrt k + 1
def maskWidth (k : ℕ) := 2 * (scale k + atRoot k) + tail k

section

variable (m : DimFamily) (k : ℕ)
local notation "κ" => scale k
local notation "idx" => atRoot k
local notation "ok" => atRoot k ≤ k
local notation "W" => width k
local notation "q" => modulus k
local notation "r" => scale k + atRoot k
local notation "w" => maskWidth k
local notation "e" => tail k
local notation "v" => 2^(scale k + atRoot k)
local notation "p" => 2^(maskWidth k)
local notation "B" => 2^(tail k)
local notation "b" => scale k + atRoot k + tail k
local notation "a" => width k - (scale k + atRoot k)
local notation "l" => 2^(width k - maskWidth k)
local notation "h" => 2^(scale k + atRoot k + tail k)

theorem twice : idx = 2*e := rfl

theorem fits (hk : ok) : r ≤ w ∧ w ≤ width idx ∧ width idx ≤ W := by
  have hw : 4*κ + idx ≤ width idx := by
    unfold width scale
    nlinarith [square_bound k]
  have h₀ : idx ≤ κ := le_trans hk (Nat.le_succ _)
  have ht := twice k
  unfold maskWidth
  exact ⟨by omega,by omega,(NativeTriangle.bits_fit k hk).2.2⟩

theorem split : p = v*h := by
  rw [← pow_add]
  congr 1
  unfold maskWidth
  omega

theorem large (hk : ok) : q = l*p := by
  have hw := (fits k hk).2.1.trans (fits k hk).2.2
  rw [← pow_add,Nat.sub_add_cancel hw]
  unfold modulus
  rfl

theorem power (hk : ok) : 2^a = l*2^b := by
  have hw := (fits k hk).2.1.trans (fits k hk).2.2
  rw [← pow_add]
  congr 1
  unfold maskWidth at *
  omega

theorem scales (hk : ok) (i : Fin (native k).levels) :
    2^(i.val-a) * (l*B) ≤ 2^a := by
  have hw := (fits k hk).2.1.trans (fits k hk).2.2
  have hi : i.val < W := i.isLt
  rw [← pow_add,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  unfold maskWidth at *
  omega

theorem tail_small : negligible (fun i ↦ ENNReal.ofReal ((1/2:ℝ)^tail i)) := by
  have hg : Tendsto tail atTop atTop := by
    rw [tendsto_atTop]
    intro n
    filter_upwards [Mini.Remix.grows.eventually (eventually_ge_atTop (2*n))] with i hi
    rw [twice] at hi
    omega
  intro n
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((DiscreteGaussianTail.half_pow_negligible (2*n)).comp hg) (fun _ ↦ bot_le) ?_
  intro i
  have hs : i ≤ tail i ^ 2 := by rw [sq]; exact (Nat.lt_succ_sqrt i).le
  have he : (i : ℝ≥0∞) ≤ (tail i : ℝ≥0∞)^2 := by exact_mod_cast hs
  simp only [Function.comp_apply,pow_mul]
  gcongr

end

end

/-! ## Room for the discarded low bits and the full top-level signal -/

section

variable (m : DimFamily) (k : ℕ)
local notation "idx" => atRoot k
local notation "ok" => atRoot k ≤ k
local notation "d" => m.len k
local notation "T" => Nat.choose (m.len k) 2
local notation "M" => count k
local notation "N" => dimension k
local notation "rad" => wideRadius k
local notation "retry" => retries k
local notation "e" => tail k
local notation "v" => 2^(scale k + atRoot k)
local notation "u" => 2^(width k - (scale k + atRoot k))
local notation "B" => 2^(tail k)
local notation "a" => width k - (scale k + atRoot k)
local notation "C" => Recycle.cost (Nat.choose (m.len k) 2) (count k)
local notation "loss" => Reduction.loss (count k) (wideRadius k) (retries k)
local notation "step" => NativeResize.movement (m.len k) (Nat.choose (m.len k) 2)
  (2^(width k - (scale k + atRoot k))) (2^(tail k))
local notation "H" => Recycle.Col (2^(scale k+atRoot k)) (m.len k)
local notation "rate" => (count k : ℝ) * (1/2:ℝ)^(tail k)

noncomputable def cap : Polynomial ℕ := 1 + size^2 + size

theorem cap_bound : step ≤ cap.eval k * (u*B) := by
  have hd : d ≤ N := m.upper k
  have ht : T ≤ N^2 := (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left hd _)
  have hb : 1 ≤ B := Nat.one_le_pow _ _ (by decide)
  rw [show step = (1+T*B+d)*u by unfold NativeResize.movement; ring]
  simp only [cap,Polynomial.eval_add,Polynomial.eval_pow,Polynomial.eval_one,size_eq]
  conv_rhs => rw [mul_comm u,← mul_assoc,add_mul _ _ B,add_mul _ _ B,one_mul]
  exact Nat.mul_le_mul_right _
    (Nat.add_le_add (Nat.add_le_add hb (Nat.mul_le_mul_right _ ht))
      (hd.trans (Nat.le_mul_of_pos_right _ hb)))

theorem flood (hk : ok) (x : ℕ) (hx : x ≤ cap.eval k * (u*B)) :
    loss x ≤ (M:ℝ) * (((cap.eval k:ℕ):ℝ) + 2) * (1/2:ℝ)^e := by
  have hw : u*B*2^e ≤ 2*rad+1 := by
    rw [Nat.mul_assoc,← pow_add,← two_mul,← twice]
    exact NativeTriangle.wide k hk
  have hh : (x:ℝ) / (2*rad+1) ≤ ((cap.eval k:ℕ):ℝ) * (1/2:ℝ)^e := by
    rw [div_pow,one_pow,mul_one_div,div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast (Nat.mul_le_mul_right (2^e) hx).trans
      (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hw)
  have hj : e ≤ idx := by rw [twice]; omega
  have ht := (retry_error_le_half_pow k).trans (pow_le_pow_of_le_one (by norm_num)
    (by norm_num) (hj.trans hk))
  unfold Reduction.loss
  rw [mul_assoc (M:ℝ)]
  exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)

noncomputable def cost := NativeTriangle.realCost v u d M rad retry B a +
  C (Fintype.card H)

theorem cost_bound (hk : ok) :
    cost m k ≤ (M:ℝ) * (2*((cap.eval k:ℕ):ℝ)+6) * (1/2:ℝ)^e := by
  have hv : 1 ≤ cap.eval k := by
    simp only [cap,Polynomial.eval_add,Polynomial.eval_one]
    omega
  have hu : 2^a ≤ cap.eval k * (u*B) :=
    (Nat.le_mul_of_pos_right _ (by positivity)).trans (Nat.le_mul_of_pos_left _ hv)
  have ht : (M:ℝ) * (1/2:ℝ)^idx ≤ rate :=
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (by rw [twice]; omega)) (by positivity)
  obtain ⟨hv,hm⟩ := NativeTriangle.rates m k hk
  unfold cost NativeTriangle.realCost
  linarith [flood k hk _ (cap_bound m k),flood k hk _ hu]

theorem cost_small : negligible (fun i ↦ ENNReal.ofReal (cost m i)) := by
  have ht := scaled (rowPolynomial * (2*cap+6)) tail_small
  refine negligible_of_eventuallyLE ?_ ht
  filter_upwards [smaller] with i hi
  apply ENNReal.ofReal_le_ofReal
  simpa only [Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_ofNat,
    rowPolynomial_eval,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] using cost_bound m i hi

end

end FormalProof4FHE.LWE.GSWOneCircular.RoundTriangle
