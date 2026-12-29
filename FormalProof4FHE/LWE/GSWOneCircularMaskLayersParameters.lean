import FormalProof4FHE.LWE.GSWOneCircularSharedLayersCorrelation

/-! # Growing depth at the reusable interval parameters -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.MaskLayers
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open Tangent.Clique.Direct.Flip.Original (size)
open IntervalCover (radiusAt)
open PrecisionBudget (span)
open FreeSet (rounds)
open Switch.Slice.Partial.Graph.Owners.Combined.Active (size_eq)

/-! ## The number of selected mask words for a given depth -/

section

def digits (k : ℕ) := rounds k + Nat.log 2 (rounds k) + 9

def depth (k : ℕ) := 5 * span k / digits k - 3

def groups (w d : ℕ) := w * ((2*(8*w)+1)^d * w)

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "w" => width (FreeSet.index k)
local notation "L" => span k
local notation "R" => rounds k
local notation "H" => Nat.log 2 (rounds k)
local notation "B" => digits k

theorem range (hr : 1 ≤ R) : 2 ≤ w ∧ 2*(8*w)+1 ≤ 2^B := by
  have hl : 1 ≤ L := hr.trans (Nat.log_le_self _ _)
  have hw : 2 ≤ w := by
    have hh : 1 ≤ FreeSet.index k := Nat.le_sqrt.mpr (by simpa using (show 1 ≤ L*R from Nat.mul_pos hl hr))
    change 2 ≤ (FreeSet.index k+1)^2
    exact (show 2 ≤ FreeSet.index k+1 by omega).trans (Nat.le_self_pow (by decide) _)
  have ha : L ≤ 2^(R+1) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) L).le
  have hb : R ≤ 2^(H+1) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) R).le
  refine ⟨hw,?_⟩
  calc
    _ ≤ 2^7 * (L*R) := by have := FreeSet.above k hr; omega
    _ ≤ 2^7 * (2^(R+1)*2^(H+1)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul ha hb)
    _ = _ := by rw [← pow_add,← pow_add]; unfold digits; congr 1; omega

theorem valid {d : ℕ} (hr : 1 ≤ R) (h : (d+3)*B ≤ 5*L) : groups w d * w ≤ N := by
  obtain ⟨_,he⟩ := range k hr
  have hw : w ≤ 2^B := by omega
  calc
    _ ≤ 2^B * ((2^B)^d * 2^B) * 2^B :=
      Nat.mul_le_mul (Nat.mul_le_mul hw (Nat.mul_le_mul (Nat.pow_le_pow_left he d) hw)) hw
    _ = 2^((d+3)*B) := by rw [← pow_mul,← pow_add,← pow_add,← pow_add]; congr 1; ring
    _ ≤ 2^(5*L) := Nat.pow_le_pow_right (by decide) h
    _ ≤ N := by
      rw [mul_comm 5,pow_mul,size_eq]
      exact (Nat.pow_le_pow_left (Nat.pow_log_le_self _ (Nat.succ_ne_zero k)) 5).trans
        (Nat.le_mul_of_pos_left _ (by decide))

theorem short (hr : 1 ≤ R) : B ≤ 11*R := by
  unfold digits
  have := Nat.log_le_self 2 R
  omega

end

end

/-! ## The depth tends to infinity at a controlled rate -/

section

theorem little (c : ℕ) : ∀ᶠ i in atTop, c * digits i ≤ span i := by
  filter_upwards [FreeSet.ready,FreeSet.sparsity c] with i hh h
  have hr : 1 ≤ rounds i := hh.2.1
  refine (Nat.mul_le_mul_left c ((short i hr).trans ?_)).trans h
  unfold FreeSet.amount
  exact Nat.mul_le_mul (by decide) (Nat.le_self_pow (by decide) _)

theorem growing : Tendsto depth atTop atTop := by
  apply tendsto_atTop.mpr
  intro a
  filter_upwards [little (a+3)] with i hi
  have hd : a+3 ≤ 5 * span i / digits i :=
    (Nat.le_div_iff_mul_le (by unfold digits; omega)).mpr
      (hi.trans (Nat.le_mul_of_pos_left _ (by decide)))
  unfold depth
  omega

theorem supports : ∀ᶠ i in atTop, ∀ d ≤ depth i, 2 ≤ width (FreeSet.index i) ∧
    groups (width (FreeSet.index i)) d * width (FreeSet.index i) ≤ dimension i := by
  filter_upwards [FreeSet.ready,little 3] with i hh hp
  have hr : 1 ≤ rounds i := hh.2.1
  intro d hd
  refine ⟨(range i hr).1,valid i hr ?_⟩
  have hu : 3 ≤ 5 * span i / digits i :=
    (Nat.le_div_iff_mul_le (by unfold digits; omega)).mpr
      (hp.trans (Nat.le_mul_of_pos_left _ (by decide)))
  unfold depth at hd
  exact (Nat.le_div_iff_mul_le (by unfold digits; omega)).mp (by omega)

theorem lower_order (c : ℕ) :
    ∀ᶠ i in atTop, c * (Nat.log 2 (rounds i) + 9) ≤ rounds i := by
  filter_upwards [FreeSet.ready,FreeSet.growing.eventually
    (IntervalBits.log_grows.eventually (eventually_polynomial_lt
      (Polynomial.C c * (Polynomial.X + 9))))] with i h hi
  have he : c * (Nat.log 2 (rounds i) + 9) ≤ 2^(Nat.log 2 (rounds i)) := by
    simpa only [Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_X,
      Polynomial.eval_ofNat] using! hi.le
  exact he.trans (Nat.pow_log_le_self _ (Nat.ne_of_gt h.2.1))

theorem depth_le (k : ℕ) : depth k * rounds k ≤ 5 * span k := by
  unfold depth
  exact (Nat.mul_le_mul (Nat.sub_le _ _) (show rounds k ≤ digits k by unfold digits; omega)).trans
    (Nat.div_mul_le_self _ _)

theorem approaches (c : ℕ) :
    ∀ᶠ i in atTop, (5*c-1)*span i ≤ c * rounds i * depth i := by
  filter_upwards [little (8*c),lower_order (10*c)] with i h₁ h₂
  have he : 5 * span i ≤ (depth i+4) * digits i := by
    have hh := Nat.div_add_mod (5 * span i) (digits i)
    have ht := Nat.mod_lt (5 * span i) (show 0 < digits i by unfold digits; omega)
    have hl : 5 * span i / digits i + 1 ≤ depth i + 4 := by unfold depth; omega
    refine le_trans ?_ (Nat.mul_le_mul_right _ hl)
    rw [add_mul,one_mul,mul_comm _ (digits i)]
    omega
  have ha : 2*c*depth i * (Nat.log 2 (rounds i)+9) ≤ span i := by
    nlinarith only [Nat.mul_le_mul_left (depth i) h₂,depth_le i]
  have hb := Nat.mul_le_mul_left (2*c) he
  rw [Nat.sub_mul,one_mul]
  refine Nat.sub_le_iff_le_add.mpr ?_
  unfold digits at hb h₁
  linarith only [hb,h₁,ha]

end

/-! ## A negligible comparison error uniform in the choice of depth -/

section
variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "W" => width k
local notation "R" => radiusAt k
local notation "t" => retries k
local notation "w" => width (FreeSet.index k)
local notation "β" => (1/2:ℝ)^width (FreeSet.index k)

noncomputable def corr (m : ℕ) := (5*((k:ℝ)+1)) * (m * β) + W * β

theorem positive (m : ℕ) : 0 ≤ corr k m := by unfold corr; positivity

theorem estimate (m : ℕ) {d : ℕ} (hd : d ≤ depth k) :
    SharedLayers.cost m d w ≤ corr k m := by
  have hh : d ≤ 5 * (k+1) := hd.trans (by
    unfold depth
    exact (Nat.sub_le _ _).trans ((Nat.div_le_self _ _).trans
      (Nat.mul_le_mul_left _ (Nat.log_le_self _ _))))
  have hw : w ≤ W := Nat.pow_le_pow_left (Nat.succ_le_succ (FreeSet.below_outer k)) 2
  unfold corr SharedLayers.cost
  refine add_le_add (mul_le_mul_of_nonneg_right ?_ (by positivity))
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hw) (by positivity))
  exact_mod_cast hh

noncomputable def charge (m : ℕ) := NativeParity.price R t N M W N w (corr k m)

end

theorem corr_negligible (P : Polynomial ℕ) :
    negligible (fun k ↦ ENNReal.ofReal (corr k (P.eval k))) := by
  have ha := scaled (5 * (Polynomial.X+1)) (scaled P FreeSet.decay)
  have hb := scaled ((Polynomial.X+1)^2) FreeSet.decay
  simpa only [corr,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one,
    Polynomial.eval_ofNat,Polynomial.eval_pow,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
    using! negligible_ofReal_add ha hb

theorem small (P : Polynomial ℕ) :
    negligible (fun k ↦ ENNReal.ofReal (charge k (P.eval k))) := by
  have hm := IntervalAC0.small (corr_negligible P)
  have hh : negligible (fun k ↦ ENNReal.ofReal
      ((count k:ℝ) * (dimension k * (1/2:ℝ)^width (FreeSet.index k)))) := by
    simpa only [rowPolynomial_eval,Tangent.Clique.Direct.Flip.Original.size_eq]
      using! scaled rowPolynomial (scaled size FreeSet.decay)
  refine negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal ?_) (negligible_ofReal_add hm hh)
  unfold charge NativeParity.price IntervalAC0.charge
  exact add_le_add (le_add_of_nonneg_right (by positivity)) le_rfl

end FormalProof4FHE.LWE.GSWOneCircular.MaskLayers
