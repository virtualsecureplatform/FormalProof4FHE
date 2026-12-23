import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationNativeFine

/-! # Logarithmically many hidden bits for an inverse polynomial target -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.NativeSIS.Fine
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine.Rigidity.Public.Rows.Projection
open LeftoverHash LatticeCrypto
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public.Rows (Mask narrowBox)
open TFHE.NoiseBounds
open scoped Classical
open Disclosure.Selective.Counts
open Correction.Affine.Rigidity.Public (swap)
variable (k : ℕ)

local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "pub" => publicSamples k
local notation "E" => wideRadius k
local notation "row" => publicColumn (native k) (n := N) (p := pub)
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "V" => Fin N → R

local notation "key" => fixedRealView (p := pub) (native k) (fresh k)
local notation "J" => Option (Fin N) × Fin M
variable (s : Secret k)


open Filter
open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled eventually_small frequently_large largeWin tolerance)
open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable (Q : Polynomial ℕ)

noncomputable def allowance := 4 * Q * (size + 1) * rowPolynomial

noncomputable def bits :=
  min (Nat.clog 2 ((allowance Q).eval k)) (scale k ^ 2 - 2 * scale k)

theorem divides : 2 ^ bits k Q ∣ GSWOneCircular.weight k :=
  pow_dvd_pow 2 (min_le_right _ _)

theorem bits_eq : ∀ᶠ j in atTop, bits j Q = Nat.clog 2 ((allowance Q).eval j) := by
  filter_upwards [eventually_polynomial_lt (allowance Q),eventually_ge_atTop 3] with j hp hj
  apply min_eq_left
  have ht : Nat.clog 2 ((allowance Q).eval j) ≤ j :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hp.le
  unfold scale
  have : j + 2 * (j+1) ≤ (j+1)^2 := by nlinarith
  omega

theorem loss_budget : ∀ᶠ j in atTop,
    ((Q.eval j : ℕ) : ℝ) * loss j (2 ^ bits j Q) ≤ 1/2 := by
  filter_upwards [bits_eq Q] with j h
  have ht := Nat.le_pow_clog (by decide : 1 < 2) ((allowance Q).eval j)
  rw [← h] at ht
  simp only [allowance,Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_mul,
    Polynomial.eval_ofNat,size_eq,rowPolynomial_eval] at ht
  rw [loss,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
  have hu : (4:ℝ) * Q.eval j * (dimension j + 1) * count j ≤ ((2 ^ bits j Q : ℕ) : ℝ) := by
    exact_mod_cast ht
  convert hu using 1
  ring

noncomputable def rate (G : Assisted k) := assistedRate k (divides k Q) G

theorem log_bound (hl : Hard dimension) (B : Polynomial ℕ) (G : ∀ n, Assisted n)
    (hg : ∀ n u o, fits n (G n u o) (B.eval n)) :
    ∀ᶠ n in atTop, ((Q.eval n : ℕ) : ℝ) * rate n Q (G n) < 1 := by
  choose a ha using fun n ↦ fixing n (divides n Q) (G n)
  have hs := sis_of_binary hl B (fun n ↦ G n (a n).1 (a n).2) (fun n ↦ hg n _ _)
  have hn := eventually_small (scaled (2*Q) (negligible_ofReal_add hs
    (negligible_ofReal_add (negligible_ofReal_add penalty_small penalty_small)
      DiscreteGaussianTail.half_pow_negligible)))
  filter_upwards [hn,loss_budget Q] with n he hb
  simp only [Polynomial.eval_mul,Polynomial.eval_ofNat,Nat.cast_mul,Nat.cast_ofNat] at he
  have hu := mul_le_mul_of_nonneg_left (ha n) (Nat.cast_nonneg (α := ℝ) (Q.eval n))
  unfold charge at hu
  unfold rate
  linarith only [hu,he,hb]


/-- The public precision depends on the desired accuracy and the polynomial
loss. The circuit budget may depend on both. -/
def LogTransfer :=
  ∀ (B : Polynomial ℕ) (G : ∀ n, System.Algorithm n),
    (∀ n, System.FitsAll n (G n) (B.eval n)) →
    ∀ d : ℕ, ∃ (P L : Polynomial ℕ) (F : ∀ n, Assisted n),
      (∀ n u o, fits n (F n u o) (P.eval n)) ∧
      ∀ᶠ n in atTop, fullRate n (G n) ≤
        ((L.eval n : ℕ) : ℝ) * rate n ((Polynomial.X+1)^d * L) (F n) +
          1 / ((n:ℝ)+1)^d

theorem circular_of_log_transfer (hl : Hard dimension) (ht : LogTransfer) : Circular := by
  apply (circular_iff_oneWay hl).mpr
  intro B G hg
  by_contra hn
  obtain ⟨d,hd⟩ := frequently_large G hn
  obtain ⟨P,L,F,hf,ht'⟩ := ht (System.cost B) (fun n ↦ System.complete n (G n))
    (fun n ↦ System.complete_gates n (G n) B (hg n)) d
  obtain ⟨n,hg',hu,hb⟩ := (hd.and_eventually
    (ht'.and (log_bound ((Polynomial.X+1)^d * L) hl P F hf))).exists
  have hfull := (System.completeness n (G n)).trans
    (full_bounds n (System.complete n (G n))).1
  simp only [Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_X,
    Polynomial.eval_one,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one] at hb
  have hp : 0 < ((n:ℝ)+1)^d := by positivity
  have hlower := mul_lt_mul_of_pos_left (hg'.trans_le (hfull.trans hu)) hp
  unfold Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle.tolerance at hlower
  rw [mul_left_comm,mul_div_cancel₀ _ hp.ne',mul_add,mul_div_cancel₀ _ hp.ne'] at hlower
  have hm : (1:ℝ) ≤ d.factorial := by exact_mod_cast Nat.factorial_pos d
  linarith only [hm,hlower,hb]


end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.NativeSIS.Fine
