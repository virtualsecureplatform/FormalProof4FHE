/-
Copyright (c) 2026 Kotaro Matsuoka. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Kotaro Matsuoka
-/

module

public import FormalProof4FHE.LWE.Estimator.Interval
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

/-!
# Real-Analysis Soundness Proofs for Certified Interval Arithmetic

This module proves that every rational interval enclosure in
`FormalProof4FHE.LWE.Estimator.Interval` genuinely brackets the corresponding
exact mathematical quantity over `ℝ`, using only Lean's standard axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace FormalProof4FHE.LWE.Estimator.Interval

/-- Semantic containment: `x ∈ [I.lo, I.hi]` in `ℝ`. -/
def Contains (I : Interval) (x : ℝ) : Prop :=
  (I.lo : ℝ) ≤ x ∧ x ≤ (I.hi : ℝ)

theorem Contains.valid {I : Interval} {x : ℝ} (h : I.Contains x) : I.Valid := by
  exact_mod_cast h.1.trans h.2

theorem Contains.mono {I J : Interval} {x : ℝ} (h : I.Contains x)
    (hlo : J.lo ≤ I.lo) (hhi : I.hi ≤ J.hi) : J.Contains x :=
  ⟨le_trans (by exact_mod_cast hlo) h.1, le_trans h.2 (by exact_mod_cast hhi)⟩

/-! ### Exact integer floor/ceil and outward dyadic rounding -/

private theorem int_fdiv_mul_le {a : ℤ} {d : ℕ} (hd : 0 < d) :
    Int.fdiv a (d : ℤ) * (d : ℤ) ≤ a := by
  have hmod : 0 ≤ Int.fmod a (d : ℤ) := Int.fmod_nonneg_of_pos a (by omega)
  have hdiv := Int.mul_fdiv_add_fmod a (d : ℤ)
  linarith [mul_comm (d : ℤ) (Int.fdiv a (d : ℤ))]

private theorem int_lt_fdiv_add_one_mul {a : ℤ} {d : ℕ} (hd : 0 < d) :
    a < (Int.fdiv a (d : ℤ) + 1) * (d : ℤ) := by
  have hmod := Int.fmod_lt_of_pos a (show (0 : ℤ) < (d : ℤ) by omega)
  have hdiv := Int.mul_fdiv_add_fmod a (d : ℤ)
  linarith [mul_comm (d : ℤ) (Int.fdiv a (d : ℤ))]

theorem ratFloor_le (q : ℚ) : (ratFloor q : ℚ) ≤ q := by
  unfold ratFloor
  have hd : (0 : ℚ) < (q.den : ℚ) := by exact_mod_cast q.pos
  conv_rhs => rw [← Rat.num_div_den q]
  rw [le_div_iff₀ hd]
  exact_mod_cast int_fdiv_mul_le q.pos

theorem lt_ratFloor_add_one (q : ℚ) : q < (ratFloor q : ℚ) + 1 := by
  unfold ratFloor
  have hd : (0 : ℚ) < (q.den : ℚ) := by exact_mod_cast q.pos
  conv_lhs => rw [← Rat.num_div_den q]
  rw [div_lt_iff₀ hd]
  have h := int_lt_fdiv_add_one_mul (a := q.num) q.pos
  exact_mod_cast h

theorem le_ratCeil (q : ℚ) : q ≤ (ratCeil q : ℚ) := by
  unfold ratCeil
  have hd : (0 : ℚ) < (q.den : ℚ) := by exact_mod_cast q.pos
  conv_lhs => rw [← Rat.num_div_den q]
  rw [div_le_iff₀ hd]
  have h := int_fdiv_mul_le (a := -q.num) q.pos
  have h' : q.num ≤ (-Int.fdiv (-q.num) (q.den : ℤ)) * (q.den : ℤ) := by linarith
  exact_mod_cast h'

theorem floorDyadic_le (prec : ℕ) (q : ℚ) : floorDyadic prec q ≤ q := by
  unfold floorDyadic
  have hs : (0 : ℚ) < ((2 ^ prec : ℕ) : ℚ) := by positivity
  have hd : (0 : ℚ) < (q.den : ℚ) := by exact_mod_cast q.pos
  conv_rhs => rw [← Rat.num_div_den q]
  rw [div_le_div_iff₀ hs hd]
  exact_mod_cast int_fdiv_mul_le (a := q.num * ((2 ^ prec : ℕ) : ℤ)) q.pos

theorem le_ceilDyadic (prec : ℕ) (q : ℚ) : q ≤ ceilDyadic prec q := by
  unfold ceilDyadic
  have hs : (0 : ℚ) < ((2 ^ prec : ℕ) : ℚ) := by positivity
  have hd : (0 : ℚ) < (q.den : ℚ) := by exact_mod_cast q.pos
  conv_lhs => rw [← Rat.num_div_den q]
  rw [div_le_div_iff₀ hd hs]
  have h := int_fdiv_mul_le (a := -(q.num * ((2 ^ prec : ℕ) : ℤ))) q.pos
  have h' : q.num * ((2 ^ prec : ℕ) : ℤ) ≤
      (-Int.fdiv (-(q.num * ((2 ^ prec : ℕ) : ℤ))) (q.den : ℤ)) * (q.den : ℤ) := by linarith
  exact_mod_cast h'

theorem sub_inv_twoPow_lt_floorDyadic (prec : ℕ) (q : ℚ) :
    q - 1 / ((2 ^ prec : ℕ) : ℚ) < floorDyadic prec q := by
  unfold floorDyadic
  have hs : (0 : ℚ) < ((2 ^ prec : ℕ) : ℚ) := by positivity
  have hd : (0 : ℚ) < (q.den : ℚ) := by exact_mod_cast q.pos
  have hlt := int_lt_fdiv_add_one_mul (a := q.num * ((2 ^ prec : ℕ) : ℤ)) q.pos
  have hltQ : (q.num : ℚ) * ((2 ^ prec : ℕ) : ℚ) - (q.den : ℚ) <
      (Int.fdiv (q.num * ((2 ^ prec : ℕ) : ℤ)) (q.den : ℤ) : ℚ) * (q.den : ℚ) := by
    have : q.num * ((2 ^ prec : ℕ) : ℤ) - (q.den : ℤ) <
        Int.fdiv (q.num * ((2 ^ prec : ℕ) : ℤ)) (q.den : ℤ) * (q.den : ℤ) := by linarith
    exact_mod_cast this
  conv_lhs => rw [← Rat.num_div_den q]
  have h1 : (q.num : ℚ) / (q.den : ℚ) - 1 / ((2 ^ prec : ℕ) : ℚ) =
      ((q.num : ℚ) * ((2 ^ prec : ℕ) : ℚ) - (q.den : ℚ)) / ((q.den : ℚ) * ((2 ^ prec : ℕ) : ℚ)) := by
    field_simp [hs.ne', hd.ne']
  have h2 : (Int.fdiv (q.num * ((2 ^ prec : ℕ) : ℤ)) (q.den : ℤ) : ℚ) / ((2 ^ prec : ℕ) : ℚ) =
      ((Int.fdiv (q.num * ((2 ^ prec : ℕ) : ℤ)) (q.den : ℤ) : ℚ) * (q.den : ℚ)) /
        ((q.den : ℚ) * ((2 ^ prec : ℕ) : ℚ)) := by
    field_simp [hs.ne', hd.ne']
  rw [h1, h2]
  exact div_lt_div_of_pos_right hltQ (mul_pos hd hs)

theorem ceilDyadic_lt_add_inv_twoPow (prec : ℕ) (q : ℚ) :
    ceilDyadic prec q < q + 1 / ((2 ^ prec : ℕ) : ℚ) := by
  unfold ceilDyadic
  have hs : (0 : ℚ) < ((2 ^ prec : ℕ) : ℚ) := by positivity
  have hd : (0 : ℚ) < (q.den : ℚ) := by exact_mod_cast q.pos
  have hlt := int_lt_fdiv_add_one_mul (a := -(q.num * ((2 ^ prec : ℕ) : ℤ))) q.pos
  have hltQ : (-Int.fdiv (-(q.num * ((2 ^ prec : ℕ) : ℤ))) (q.den : ℤ) : ℚ) * (q.den : ℚ) <
      (q.num : ℚ) * ((2 ^ prec : ℕ) : ℚ) + (q.den : ℚ) := by
    have : (-Int.fdiv (-(q.num * ((2 ^ prec : ℕ) : ℤ))) (q.den : ℤ)) * (q.den : ℤ) <
        q.num * ((2 ^ prec : ℕ) : ℤ) + (q.den : ℤ) := by linarith
    exact_mod_cast this
  conv_rhs => rw [← Rat.num_div_den q]
  have h1 : (-Int.fdiv (-(q.num * ((2 ^ prec : ℕ) : ℤ))) (q.den : ℤ) : ℚ) / ((2 ^ prec : ℕ) : ℚ) =
      ((-Int.fdiv (-(q.num * ((2 ^ prec : ℕ) : ℤ))) (q.den : ℤ) : ℚ) * (q.den : ℚ)) /
        ((q.den : ℚ) * ((2 ^ prec : ℕ) : ℚ)) := by
    field_simp [hs.ne', hd.ne']
  have h2 : (q.num : ℚ) / (q.den : ℚ) + 1 / ((2 ^ prec : ℕ) : ℚ) =
      ((q.num : ℚ) * ((2 ^ prec : ℕ) : ℚ) + (q.den : ℚ)) / ((q.den : ℚ) * ((2 ^ prec : ℕ) : ℚ)) := by
    field_simp [hs.ne', hd.ne']
  rw [h1, h2]
  exact div_lt_div_of_pos_right hltQ (mul_pos hd hs)

theorem Contains.roundOut {I : Interval} {x : ℝ} (h : I.Contains x) (prec : ℕ := defaultPrec) :
    (I.roundOut prec).Contains x :=
  h.mono (floorDyadic_le prec I.lo) (le_ceilDyadic prec I.hi)

/-! ### Basic arithmetic soundness -/

theorem point_contains (x : ℚ) : (point x).Contains (x : ℝ) :=
  ⟨le_rfl, le_rfl⟩

theorem ofNat_contains (n : ℕ) : (ofNat n).Contains (n : ℝ) := by
  simpa [ofNat] using point_contains (n : ℚ)

theorem ofInt_contains (z : ℤ) : (ofInt z).Contains (z : ℝ) := by
  simpa [ofInt] using point_contains (z : ℚ)

theorem Contains.add {A B : Interval} {x y : ℝ} (hx : A.Contains x) (hy : B.Contains y) :
    (Interval.add A B).Contains (x + y) := by
  refine ⟨?_, ?_⟩ <;> simp only [Interval.add, Rat.cast_add] <;> linarith [hx.1, hx.2, hy.1, hy.2]

theorem Contains.neg {A : Interval} {x : ℝ} (hx : A.Contains x) :
    (Interval.neg A).Contains (-x) := by
  refine ⟨?_, ?_⟩ <;> simp only [Interval.neg, Rat.cast_neg] <;> linarith [hx.1, hx.2]

theorem Contains.sub {A B : Interval} {x y : ℝ} (hx : A.Contains x) (hy : B.Contains y) :
    (Interval.sub A B).Contains (x - y) := by
  refine ⟨?_, ?_⟩ <;> simp only [Interval.sub, Rat.cast_sub] <;> linarith [hx.1, hx.2, hy.1, hy.2]

theorem Contains.scaleNonneg {A : Interval} {x : ℝ} (hx : A.Contains x) {c : ℚ} (hc : 0 ≤ c) :
    (Interval.scaleNonneg c A).Contains ((c : ℝ) * x) := by
  have hc' : (0 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  refine ⟨?_, ?_⟩ <;> simp only [Interval.scaleNonneg, Rat.cast_mul]
  · exact mul_le_mul_of_nonneg_left hx.1 hc'
  · exact mul_le_mul_of_nonneg_left hx.2 hc'

theorem mul_of_nonneg {A B : Interval} (hA : 0 ≤ A.lo) (hB : 0 ≤ B.lo) :
    Interval.mul A B = ⟨A.lo * B.lo, A.hi * B.hi⟩ := by
  unfold Interval.mul
  rw [ite_eq_left hA, ite_eq_left hB]

theorem Contains.mul {A B : Interval} {x y : ℝ} (hx : A.Contains x) (hy : B.Contains y) :
    (Interval.mul A B).Contains (x * y) := by
  rcases hx with ⟨ha1, ha2⟩
  rcases hy with ⟨hb1, hb2⟩
  unfold Interval.mul
  by_cases hAlo : 0 ≤ A.lo
  · rw [ite_eq_left hAlo]
    have hAloR : (0 : ℝ) ≤ A.lo := by exact_mod_cast hAlo
    by_cases hBlo : 0 ≤ B.lo
    · rw [ite_eq_left hBlo]
      have hBloR : (0 : ℝ) ≤ B.lo := by exact_mod_cast hBlo
      exact ⟨by dsimp only; push_cast; nlinarith, by dsimp only; push_cast; nlinarith⟩
    · rw [ite_eq_right hBlo]
      have hBloR : (B.lo : ℝ) < 0 := by exact_mod_cast (not_le.mp hBlo)
      by_cases hBhi : B.hi ≤ 0
      · rw [ite_eq_left hBhi]
        have hBhiR : (B.hi : ℝ) ≤ 0 := by exact_mod_cast hBhi
        exact ⟨by dsimp only; push_cast; nlinarith, by dsimp only; push_cast; nlinarith⟩
      · rw [ite_eq_right hBhi]
        have hBhiR : (0 : ℝ) < B.hi := by exact_mod_cast (not_le.mp hBhi)
        exact ⟨by dsimp only; push_cast; nlinarith, by dsimp only; push_cast; nlinarith⟩
  · rw [ite_eq_right hAlo]
    have hAloR : (A.lo : ℝ) < 0 := by exact_mod_cast (not_le.mp hAlo)
    by_cases hAhi : A.hi ≤ 0
    · rw [ite_eq_left hAhi]
      have hAhiR : (A.hi : ℝ) ≤ 0 := by exact_mod_cast hAhi
      by_cases hBlo : 0 ≤ B.lo
      · rw [ite_eq_left hBlo]
        have hBloR : (0 : ℝ) ≤ B.lo := by exact_mod_cast hBlo
        exact ⟨by dsimp only; push_cast; nlinarith, by dsimp only; push_cast; nlinarith⟩
      · rw [ite_eq_right hBlo]
        have hBloR : (B.lo : ℝ) < 0 := by exact_mod_cast (not_le.mp hBlo)
        by_cases hBhi : B.hi ≤ 0
        · rw [ite_eq_left hBhi]
          have hBhiR : (B.hi : ℝ) ≤ 0 := by exact_mod_cast hBhi
          exact ⟨by dsimp only; push_cast; nlinarith, by dsimp only; push_cast; nlinarith⟩
        · rw [ite_eq_right hBhi]
          have hBhiR : (0 : ℝ) < B.hi := by exact_mod_cast (not_le.mp hBhi)
          exact ⟨by dsimp only; push_cast; nlinarith, by dsimp only; push_cast; nlinarith⟩
    · rw [ite_eq_right hAhi]
      have hAhiR : (0 : ℝ) < A.hi := by exact_mod_cast (not_le.mp hAhi)
      by_cases hBlo : 0 ≤ B.lo
      · rw [ite_eq_left hBlo]
        have hBloR : (0 : ℝ) ≤ B.lo := by exact_mod_cast hBlo
        exact ⟨by dsimp only; push_cast; nlinarith, by dsimp only; push_cast; nlinarith⟩
      · rw [ite_eq_right hBlo]
        have hBloR : (B.lo : ℝ) < 0 := by exact_mod_cast (not_le.mp hBlo)
        by_cases hBhi : B.hi ≤ 0
        · rw [ite_eq_left hBhi]
          have hBhiR : (B.hi : ℝ) ≤ 0 := by exact_mod_cast hBhi
          exact ⟨by dsimp only; push_cast; nlinarith, by dsimp only; push_cast; nlinarith⟩
        · rw [ite_eq_right hBhi]
          have hBhiR : (0 : ℝ) < B.hi := by exact_mod_cast (not_le.mp hBhi)
          refine ⟨?_, ?_⟩
          · change (((if A.lo * B.hi ≤ A.hi * B.lo then A.lo * B.hi else A.hi * B.lo : ℚ) : ℝ)) ≤ x * y
            split_ifs with h12 <;> push_cast
            · by_cases hx0 : 0 ≤ x
              · have : (A.hi : ℝ) * B.lo ≤ x * y := by nlinarith
                have h12R : (A.lo : ℝ) * B.hi ≤ (A.hi : ℝ) * B.lo := by exact_mod_cast h12
                linarith
              · nlinarith
            · by_cases hx0 : 0 ≤ x
              · nlinarith
              · have : (A.lo : ℝ) * B.hi ≤ x * y := by nlinarith
                have h12R : (A.hi : ℝ) * B.lo < (A.lo : ℝ) * B.hi := by exact_mod_cast (not_le.mp h12)
                linarith
          · change x * y ≤ (((if A.lo * B.lo ≤ A.hi * B.hi then A.hi * B.hi else A.lo * B.lo : ℚ) : ℝ))
            split_ifs with h34 <;> push_cast
            · by_cases hx0 : 0 ≤ x
              · nlinarith
              · have : x * y ≤ (A.lo : ℝ) * B.lo := by nlinarith
                have h34R : (A.lo : ℝ) * B.lo ≤ (A.hi : ℝ) * B.hi := by exact_mod_cast h34
                linarith
            · by_cases hx0 : 0 ≤ x
              · have : x * y ≤ (A.hi : ℝ) * B.hi := by nlinarith
                have h34R : (A.hi : ℝ) * B.hi < (A.lo : ℝ) * B.lo := by exact_mod_cast (not_le.mp h34)
                linarith
              · nlinarith

theorem Contains.mulRound {A B : Interval} {x y : ℝ} (hx : A.Contains x) (hy : B.Contains y)
    (prec : ℕ := defaultPrec) : (Interval.mulRound A B prec).Contains (x * y) :=
  (hx.mul hy).roundOut prec

theorem Contains.invPos {A : Interval} {x : ℝ} (hx : A.Contains x) (hpos : 0 < A.lo)
    (prec : ℕ := defaultPrec) : (Interval.invPos A prec).Contains x⁻¹ := by
  have hloPos : (0 : ℝ) < (A.lo : ℝ) := by exact_mod_cast hpos
  have hxPos : 0 < x := lt_of_lt_of_le hloPos hx.1
  have hraw : (⟨1 / A.hi, 1 / A.lo⟩ : Interval).Contains x⁻¹ := by
    refine ⟨?_, ?_⟩
    · change ((1 / A.hi : ℚ) : ℝ) ≤ x⁻¹
      rw [one_div, Rat.cast_inv]
      exact inv_anti₀ hxPos hx.2
    · change x⁻¹ ≤ ((1 / A.lo : ℚ) : ℝ)
      rw [one_div, Rat.cast_inv]
      exact inv_anti₀ hloPos hx.1
  unfold Interval.invPos
  rw [ite_eq_left hpos]
  exact hraw.roundOut _

theorem Contains.divPos {A B : Interval} {x y : ℝ} (hx : A.Contains x) (hy : B.Contains y)
    (hpos : 0 < B.lo) (prec : ℕ := defaultPrec) : (Interval.divPos A B prec).Contains (x / y) := by
  rw [div_eq_mul_inv]
  exact hx.mulRound (hy.invPos hpos prec) prec

theorem Contains.divNat {A : Interval} {x : ℝ} (hx : A.Contains x) {n : ℕ} (hn : 0 < n)
    (prec : ℕ := defaultPrec) : (Interval.divNat A n prec).Contains (x / (n : ℝ)) := by
  unfold Interval.divNat
  rw [ite_eq_right (by simp [hn.ne'])]
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hraw : (⟨A.lo / (n : ℚ), A.hi / (n : ℚ)⟩ : Interval).Contains (x / (n : ℝ)) := by
    refine ⟨?_, ?_⟩ <;> dsimp only <;> push_cast
    · exact div_le_div_of_nonneg_right hx.1 hnR.le
    · exact div_le_div_of_nonneg_right hx.2 hnR.le
  exact hraw.roundOut prec

theorem twoPowInt_cast (k : ℤ) : (twoPowInt k : ℝ) = (2 : ℝ) ^ k := by
  unfold twoPowInt
  split_ifs with h
  · have hk : (k.toNat : ℤ) = k := Int.toNat_of_nonneg h
    rw [← hk, zpow_natCast]
    push_cast
    rfl
  · have hk : ((-k).toNat : ℤ) = -k := Int.toNat_of_nonneg (by omega)
    have hkeq : k = -((-k).toNat : ℤ) := by omega
    conv_rhs => rw [hkeq, zpow_neg, zpow_natCast]
    simp [one_div]

/-! ### Square root soundness -/

theorem sqrtRat_contains (x : ℚ) (hx : 0 ≤ x) (prec : ℕ := defaultPrec) :
    (sqrtRat x prec).Contains (Real.sqrt (x : ℝ)) := by
  unfold sqrtRat
  split_ifs with hle
  · have hx0 : x = 0 := le_antisymm hle hx
    subst hx0
    simp [Contains, point]
  · push Not at hle
    have hnumPos : 0 < x.num := Rat.num_pos.mpr hle
    have hnumEq : (x.num.toNat : ℤ) = x.num := Int.toNat_of_nonneg (le_of_lt hnumPos)
    have hdenPos : (0 : ℝ) < (x.den : ℝ) := by exact_mod_cast x.pos
    set scale : ℕ := 2 ^ prec
    set scaled : ℕ := x.num.toNat * (scale * scale) / x.den
    set r : ℕ := Nat.sqrt scaled
    have hxEq : (x : ℝ) = (x.num.toNat : ℝ) / (x.den : ℝ) := by
      conv_lhs => rw [Rat.cast_def, ← hnumEq, Int.cast_natCast]
    refine ⟨?_, ?_⟩
    · change (((r : ℚ) / (scale : ℚ) : ℚ) : ℝ) ≤ Real.sqrt (x : ℝ)
      rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]
      rw [Real.le_sqrt (by positivity) (by exact_mod_cast hx)]
      rw [div_pow, hxEq, div_le_div_iff₀ (by positivity) hdenPos]
      have h1 : r * r ≤ scaled := Nat.sqrt_le scaled
      have h2 : scaled * x.den ≤ x.num.toNat * (scale * scale) := Nat.div_mul_le_self _ _
      have h3 : r * r * x.den ≤ x.num.toNat * (scale * scale) :=
        le_trans (Nat.mul_le_mul_right x.den h1) h2
      have h3' : ((r : ℝ) ^ 2) * (x.den : ℝ) ≤ (x.num.toNat : ℝ) * ((scale : ℝ) ^ 2) := by
        have : (r * r * x.den : ℕ) ≤ x.num.toNat * (scale * scale) := h3
        exact_mod_cast (by simpa [sq] using this)
      linarith
    · change Real.sqrt (x : ℝ) ≤ ((((r + 1 : ℕ) : ℚ) / (scale : ℚ) : ℚ) : ℝ)
      rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]
      rw [Real.sqrt_le_left (by positivity)]
      rw [div_pow, hxEq, div_le_div_iff₀ hdenPos (by positivity)]
      have h1 : scaled < (r + 1) * (r + 1) := Nat.lt_succ_sqrt scaled
      have h2 : x.num.toNat * (scale * scale) < (scaled + 1) * x.den := by
        have hrem : x.num.toNat * (scale * scale) % x.den < x.den := Nat.mod_lt _ x.pos
        have hdiv : scaled * x.den + x.num.toNat * (scale * scale) % x.den =
            x.num.toNat * (scale * scale) := by
          have := Nat.div_add_mod (x.num.toNat * (scale * scale)) x.den
          rwa [mul_comm x.den] at this
        have hadd : (scaled + 1) * x.den = scaled * x.den + x.den := by
          rw [Nat.add_mul, Nat.one_mul]
        omega
      have h3 : (scaled + 1) * x.den ≤ (r + 1) * (r + 1) * x.den :=
        Nat.mul_le_mul_right x.den h1
      have h4 : x.num.toNat * (scale * scale) ≤ (r + 1) * (r + 1) * x.den :=
        le_of_lt (lt_of_lt_of_le h2 h3)
      exact_mod_cast (by simpa [sq] using h4)

theorem Contains.sqrt {A : Interval} {x : ℝ} (hx : A.Contains x) (hnn : 0 ≤ A.lo)
    (prec : ℕ := defaultPrec) : (Interval.sqrt A prec).Contains (Real.sqrt x) := by
  have hhi : 0 ≤ A.hi := le_trans hnn (hx.valid)
  have h1 := sqrtRat_contains A.lo hnn prec
  have h2 := sqrtRat_contains A.hi hhi prec
  refine ⟨le_trans h1.1 (Real.sqrt_le_sqrt hx.1), le_trans (Real.sqrt_le_sqrt hx.2) h2.2⟩

/-! ### Fundamental constant bounds -/

theorem pi_contains : pi.Contains Real.pi := by
  refine ⟨?_, ?_⟩
  · unfold pi
    have h := Real.pi_gt_d20
    norm_num at h ⊢
    linarith
  · unfold pi
    have h := Real.pi_lt_d20
    norm_num at h ⊢
    linarith

theorem ln2_contains : ln2.Contains (Real.log 2) := by
  refine ⟨?_, ?_⟩
  · unfold ln2
    have h := Real.log_two_gt_d9
    norm_num at h ⊢
    linarith
  · unfold ln2
    have h := Real.log_two_lt_d9
    norm_num at h ⊢
    linarith

theorem eConst_contains : eConst.Contains (Real.exp 1) := by
  refine ⟨?_, ?_⟩
  · unfold eConst
    have h := Real.exp_one_gt_d9
    norm_num at h ⊢
    linarith
  · unfold eConst
    have h := Real.exp_one_lt_d9
    norm_num at h ⊢
    linarith

theorem twoPiE_contains : twoPiE.Contains (2 * Real.pi * Real.exp 1) := by
  unfold twoPiE
  have h1 := (ofNat_contains 2).mulRound pi_contains
  simpa using h1.mulRound eConst_contains

theorem sqrtTwoPi_contains : sqrtTwoPi.Contains (Real.sqrt (2 * Real.pi)) := by
  unfold sqrtTwoPi
  have h1 := (ofNat_contains 2).mulRound pi_contains
  have hnn : 0 ≤ (Interval.mulRound (ofNat 2) pi).lo := by
    unfold Interval.mulRound Interval.roundOut
    dsimp only
    have h6 : (6 : ℚ) ≤ (Interval.mul (ofNat 2) pi).lo := by
      norm_num [Interval.mul, ofNat, point, pi]
    have h1' : (0 : ℚ) ≤ (Interval.mul (ofNat 2) pi).lo - 1 / ((2 ^ defaultPrec : ℕ) : ℚ) := by
      have : 1 / ((2 ^ defaultPrec : ℕ) : ℚ) ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact_mod_cast Nat.one_le_pow defaultPrec 2 (by omega)
      linarith
    exact le_of_lt (lt_of_le_of_lt h1' (sub_inv_twoPow_lt_floorDyadic defaultPrec _))
  simpa using h1.sqrt hnn

/-! ### `exp` soundness via `Real.exp_bound` -/

theorem fact_eq (n : ℕ) : fact n = Nat.factorial n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [fact, Nat.factorial_succ, ih]

private theorem expTaylorSum_go_eq (u : ℚ) :
    ∀ (rem k : ℕ) (term acc : ℚ),
      term = u ^ k / (Nat.factorial k : ℚ) →
      expTaylorSum.go u k term acc rem =
        acc + ∑ j ∈ Finset.Ico k (k + rem), u ^ j / (Nat.factorial j : ℚ) := by
  intro rem
  induction rem with
  | zero =>
    intro k term acc _
    simp [expTaylorSum.go]
  | succ m ih =>
    intro k term acc hterm
    rw [expTaylorSum.go]
    have hnext : term * u / ((k + 1 : ℕ) : ℚ) = u ^ (k + 1) / (Nat.factorial (k + 1) : ℚ) := by
      rw [hterm, pow_succ, Nat.factorial_succ]
      push_cast
      have hkf : (Nat.factorial k : ℚ) ≠ 0 := by positivity
      have hk1 : ((k : ℚ) + 1) ≠ 0 := by positivity
      field_simp [hkf, hk1]
    rw [ih (k + 1) _ _ hnext]
    have hlt : k < k + (m + 1) := by omega
    have hadd : k + 1 + m = k + (m + 1) := by omega
    rw [hadd, Finset.sum_eq_sum_Ico_succ_bot hlt, hterm]
    ring

theorem expTaylorSum_eq (u : ℚ) (n : ℕ) :
    (expTaylorSum u n : ℝ) = ∑ k ∈ Finset.range n, (u : ℝ) ^ k / (Nat.factorial k : ℝ) := by
  unfold expTaylorSum
  have h := expTaylorSum_go_eq u n 0 1 0 (by simp)
  rw [zero_add, zero_add, Nat.Ico_zero_eq_range] at h
  rw [h]
  push_cast
  rfl

theorem expSmallRat_contains (u : ℚ) (hu : |(u : ℝ)| ≤ 1) {n : ℕ} (hn : 0 < n)
    (prec : ℕ := defaultPrec) : (expSmallRat u n prec).Contains (Real.exp (u : ℝ)) := by
  have hb := Real.exp_bound hu hn
  rw [abs_sub_le_iff] at hb
  have hau : ((if 0 ≤ u then u else -u : ℚ) : ℝ) = |(u : ℝ)| := by
    split_ifs with h
    · rw [abs_of_nonneg (by exact_mod_cast h)]
    · rw [Rat.cast_neg, abs_of_nonpos (by exact_mod_cast (le_of_not_ge h))]
  have hrem_eq : ((((if 0 ≤ u then u else -u) ^ n) * ((n + 1 : ℕ) : ℚ) /
        (((fact n) * n : ℕ) : ℚ) : ℚ) : ℝ) =
      |(u : ℝ)| ^ n * (((n.succ : ℕ) : ℝ) / ((Nat.factorial n : ℝ) * (n : ℝ))) := by
    push_cast [fact_eq, hau]
    ring
  have hraw :
      (⟨expTaylorSum u n - ((if 0 ≤ u then u else -u) ^ n) * ((n + 1 : ℕ) : ℚ) /
            (((fact n) * n : ℕ) : ℚ),
        expTaylorSum u n + ((if 0 ≤ u then u else -u) ^ n) * ((n + 1 : ℕ) : ℚ) /
            (((fact n) * n : ℕ) : ℚ)⟩ : Interval).Contains (Real.exp (u : ℝ)) := by
    refine ⟨?_, ?_⟩
    · dsimp only
      rw [Rat.cast_sub, expTaylorSum_eq, hrem_eq]
      linarith [hb.2]
    · dsimp only
      rw [Rat.cast_add, expTaylorSum_eq, hrem_eq]
      linarith [hb.1]
  simpa [expSmallRat] using hraw.roundOut prec

/-! ### `log` soundness via Mean Value Theorem on `atanh` series -/

private theorem logAtanhSum_go_eq (t : ℚ) :
    ∀ (rem j : ℕ) (tpow acc : ℚ),
      tpow = t ^ (2 * j + 1) →
      logAtanhSum.go (t * t) j tpow acc rem =
        2 * (acc + ∑ k ∈ Finset.Ico j (j + rem), t ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℚ)) := by
  intro rem
  induction rem with
  | zero =>
    intro j tpow acc _
    simp [logAtanhSum.go]
  | succ m ih =>
    intro j tpow acc htpow
    rw [logAtanhSum.go]
    have hnext : tpow * (t * t) = t ^ (2 * (j + 1) + 1) := by
      rw [htpow]; ring
    rw [ih (j + 1) _ _ hnext]
    have hlt : j < j + (m + 1) := by omega
    have hadd : j + 1 + m = j + (m + 1) := by omega
    rw [hadd, Finset.sum_eq_sum_Ico_succ_bot hlt, htpow]
    ring

theorem logAtanhSum_eq (t : ℚ) (n : ℕ) :
    (logAtanhSum t n : ℝ) =
      2 * ∑ k ∈ Finset.range n, (t : ℝ) ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ) := by
  unfold logAtanhSum
  have h := logAtanhSum_go_eq t n 0 t 0 (by simp)
  rw [zero_add, zero_add, Nat.Ico_zero_eq_range] at h
  rw [h]
  push_cast
  rfl

private theorem atanh_series_bounds (n : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    2 * ∑ k ∈ Finset.range n, t ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ) ≤
      Real.log (1 + t) - Real.log (1 - t) ∧
    Real.log (1 + t) - Real.log (1 - t) ≤
      2 * ∑ k ∈ Finset.range n, t ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ) +
        2 * t ^ (2 * n + 1) / (((2 * n + 1 : ℕ) : ℝ) * (1 - t ^ 2)) := by
  let S : ℝ → ℝ := fun x => 2 * ∑ k ∈ Finset.range n, x ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ)
  let f : ℝ → ℝ := fun x => Real.log (1 + x) - Real.log (1 - x) - S x
  have hderiv_S : ∀ x : ℝ, HasDerivAt S (2 * ∑ k ∈ Finset.range n, x ^ (2 * k)) x := by
    intro x
    have hsum : HasDerivAt (fun x : ℝ => ∑ k ∈ Finset.range n, x ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ))
        (∑ k ∈ Finset.range n, x ^ (2 * k)) x := by
      refine HasDerivAt.fun_sum (fun k _ => ?_)
      have h1 : HasDerivAt (fun x : ℝ => x ^ (2 * k + 1)) (((2 * k + 1 : ℕ) : ℝ) * x ^ (2 * k)) x := by
        simpa using hasDerivAt_pow (2 * k + 1) x
      have hne : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hdiv := h1.div_const ((2 * k + 1 : ℕ) : ℝ)
      rwa [mul_div_cancel_left₀ _ hne] at hdiv
    simpa [S] using hsum.const_mul 2
  have hderiv_f : ∀ x ∈ Set.Icc (0 : ℝ) t, HasDerivAt f (2 * x ^ (2 * n) / (1 - x ^ 2)) x := by
    intro x hx
    have hx1 : 1 + x ≠ 0 := by linarith [hx.1]
    have hx2 : 1 - x ≠ 0 := by linarith [hx.2, ht1]
    have h1 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + x)) x := by
      simpa using ((hasDerivAt_id x).const_add 1).log hx1
    have h2 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) ((-1) / (1 - x)) x := by
      simpa using ((hasDerivAt_id x).const_sub 1).log hx2
    have hsub := (h1.sub h2).sub (hderiv_S x)
    have hgeom : (∑ k ∈ Finset.range n, x ^ (2 * k)) * (1 - x ^ 2) = 1 - x ^ (2 * n) := by
      have hpow : ∀ k, x ^ (2 * k) = (x ^ 2) ^ k := fun k => by rw [pow_mul]
      simp_rw [hpow]
      rw [geom_sum_mul_neg (x ^ 2) n, ← pow_mul]
    have h1x2 : 1 - x ^ 2 ≠ 0 := by
      have : 1 - x ^ 2 = (1 - x) * (1 + x) := by ring
      rw [this]; exact mul_ne_zero hx2 hx1
    convert hsub using 1
    field_simp [hx1, hx2, h1x2]
    nlinarith [hgeom]
  have hf0 : f 0 = 0 := by
    simp [f, S]
  have hmono_f : MonotoneOn f (Set.Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
    · exact fun x hx => (hderiv_f x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hderiv_f x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' := interior_subset hx
      rw [(hderiv_f x hx').deriv]
      have hden : 0 < 1 - x ^ 2 := by nlinarith [hx'.1, hx'.2, ht1]
      have hpow : 0 ≤ x ^ (2 * n) := pow_nonneg hx'.1 (2 * n)
      positivity
  have hlo : 0 ≤ f t := by
    rw [← hf0]
    exact hmono_f ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
  let g : ℝ → ℝ := fun x =>
    2 * x ^ (2 * n + 1) / (((2 * n + 1 : ℕ) : ℝ) * (1 - t ^ 2)) - f x
  have hdenT : 0 < 1 - t ^ 2 := by nlinarith [ht0, ht1]
  have hderiv_g : ∀ x ∈ Set.Icc (0 : ℝ) t,
      HasDerivAt g (2 * x ^ (2 * n) / (1 - t ^ 2) - 2 * x ^ (2 * n) / (1 - x ^ 2)) x := by
    intro x hx
    have hpow : HasDerivAt (fun x : ℝ => x ^ (2 * n + 1)) (((2 * n + 1 : ℕ) : ℝ) * x ^ (2 * n)) x := by
      simpa using hasDerivAt_pow (2 * n + 1) x
    have hne : ((2 * n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hmul : HasDerivAt (fun x : ℝ => 2 * x ^ (2 * n + 1) / (((2 * n + 1 : ℕ) : ℝ) * (1 - t ^ 2)))
        (2 * x ^ (2 * n) / (1 - t ^ 2)) x := by
      convert (hpow.const_mul 2).div_const (((2 * n + 1 : ℕ) : ℝ) * (1 - t ^ 2)) using 1
      field_simp [hne, hdenT.ne']
    exact hmul.sub (hderiv_f x hx)
  have hmono_g : MonotoneOn g (Set.Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
    · exact fun x hx => (hderiv_g x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hderiv_g x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' := interior_subset hx
      rw [(hderiv_g x hx').deriv]
      have hpow : 0 ≤ x ^ (2 * n) := pow_nonneg hx'.1 (2 * n)
      have hle : 1 - t ^ 2 ≤ 1 - x ^ 2 := by nlinarith [hx'.1, hx'.2]
      have hdiv : 2 * x ^ (2 * n) / (1 - x ^ 2) ≤ 2 * x ^ (2 * n) / (1 - t ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) hdenT hle
      linarith
  have hg0 : g 0 = 0 := by simp [g, hf0]
  have hhi : 0 ≤ g t := by
    rw [← hg0]
    exact hmono_g ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
  constructor
  · dsimp only [f, S] at hlo; linarith
  · dsimp only [g, f, S] at hhi; linarith

theorem logUnitRat_contains (m : ℚ) (hm1 : 1 ≤ m) (hm2 : m ≤ 2) (n : ℕ := 8)
    (prec : ℕ := defaultPrec) : (logUnitRat m n prec).Contains (Real.log (m : ℝ)) := by
  unfold logUnitRat
  by_cases hmEq1 : (m == 1) = true
  · rw [ite_eq_left hmEq1]
    have h1 : m = 1 := beq_iff_eq.mp hmEq1
    subst h1
    simpa using point_contains 0
  rw [ite_eq_right hmEq1]
  dsimp only
  set t : ℚ := (m - 1) / (m + 1)
  have hm1' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hm2' : (m : ℝ) ≤ 2 := by exact_mod_cast hm2
  have ht0 : (0 : ℝ) ≤ (t : ℝ) := by
    have : 0 ≤ (m - 1) / (m + 1) := div_nonneg (by linarith) (by linarith)
    exact_mod_cast this
  have ht1 : (t : ℝ) < 1 := by
    have : (m - 1) / (m + 1) < 1 := by
      rw [div_lt_one (by linarith)]
      linarith
    exact_mod_cast this
  have hlog : Real.log (m : ℝ) = Real.log (1 + (t : ℝ)) - Real.log (1 - (t : ℝ)) := by
    have h1p : (0 : ℝ) < 1 + (t : ℝ) := by linarith
    have h1m : (0 : ℝ) < 1 - (t : ℝ) := by linarith
    rw [← Real.log_div h1p.ne' h1m.ne']
    congr 1
    have hmp : (m : ℝ) + 1 ≠ 0 := by linarith
    have htcast : (t : ℝ) = ((m : ℝ) - 1) / ((m : ℝ) + 1) := by simp [t]
    rw [htcast]
    field_simp [hmp]
    ring
  have hb := atanh_series_bounds n ht0 ht1
  rw [← hlog] at hb
  have hraw : (⟨logAtanhSum t n,
      logAtanhSum t n + 2 * (t ^ (2 * n + 1)) / (((2 * n + 1 : ℕ) : ℚ) * (1 - t * t))⟩ :
      Interval).Contains (Real.log (m : ℝ)) := by
    refine ⟨?_, ?_⟩
    · simpa [logAtanhSum_eq] using hb.1
    · change Real.log (m : ℝ) ≤ ((logAtanhSum t n + 2 * (t ^ (2 * n + 1)) /
          (((2 * n + 1 : ℕ) : ℚ) * (1 - t * t)) : ℚ) : ℝ)
      simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_sub,
        Rat.cast_ofNat, Rat.cast_one, Rat.cast_natCast, logAtanhSum_eq]
      have hsq : (t : ℝ) * (t : ℝ) = (t : ℝ) ^ 2 := (sq _).symm
      rw [hsq]
      exact hb.2
  exact hraw.roundOut prec

/-! ### `log` for arbitrary positive rationals & intervals -/

theorem frexpExp_spec (x : ℚ) (hx : 0 < x) :
    1 ≤ x * twoPowInt (-frexpExp x) ∧ x * twoPowInt (-frexpExp x) < 2 := by
  set numBits : ℤ := (Nat.log2 x.num.toNat : ℤ)
  set denBits : ℤ := (Nat.log2 x.den : ℤ)
  set k0 : ℤ := numBits - denBits
  set m0 : ℚ := x * twoPowInt (-k0)
  have hnumPos : 0 < x.num := Rat.num_pos.mpr hx
  have hnumNatPos : 0 < x.num.toNat := by omega
  have hdenPos : 0 < x.den := x.pos
  have hlogN_lo : 2 ^ Nat.log2 x.num.toNat ≤ x.num.toNat :=
    Nat.log2_self_le (Nat.ne_of_gt hnumNatPos)
  have hlogN_hi : x.num.toNat < 2 ^ (Nat.log2 x.num.toNat + 1) :=
    (Nat.log2_lt (Nat.ne_of_gt hnumNatPos)).mp (Nat.lt_succ_self _)
  have hlogD_lo : 2 ^ Nat.log2 x.den ≤ x.den :=
    Nat.log2_self_le (Nat.ne_of_gt hdenPos)
  have hlogD_hi : x.den < 2 ^ (Nat.log2 x.den + 1) :=
    (Nat.log2_lt (Nat.ne_of_gt hdenPos)).mp (Nat.lt_succ_self _)
  have hm0_real : (1 / 2 : ℝ) < (m0 : ℝ) ∧ (m0 : ℝ) < 2 := by
    have hxEq : (x : ℝ) = (x.num.toNat : ℝ) / (x.den : ℝ) := by
      have hne : (x.num.toNat : ℤ) = x.num := Int.toNat_of_nonneg (le_of_lt hnumPos)
      conv_lhs => rw [Rat.cast_def, ← hne, Int.cast_natCast]
    have hpow : (twoPowInt (-k0) : ℝ) = (2 : ℝ) ^ (Nat.log2 x.den) / (2 : ℝ) ^ (Nat.log2 x.num.toNat) := by
      rw [twoPowInt_cast]
      simp only [k0, numBits, denBits, neg_sub]
      rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, zpow_natCast]
    have hm0Eq : (m0 : ℝ) = ((x.num.toNat : ℝ) / (2 : ℝ) ^ (Nat.log2 x.num.toNat)) *
        ((2 : ℝ) ^ (Nat.log2 x.den) / (x.den : ℝ)) := by
      simp only [m0, Rat.cast_mul, hxEq, hpow]; ring
    have h1 : (1 : ℝ) ≤ (x.num.toNat : ℝ) / (2 : ℝ) ^ (Nat.log2 x.num.toNat) := by
      rw [le_div_iff₀ (by positivity), one_mul]; exact_mod_cast hlogN_lo
    have h2 : (x.num.toNat : ℝ) / (2 : ℝ) ^ (Nat.log2 x.num.toNat) < 2 := by
      rw [div_lt_iff₀ (by positivity)]
      have : (x.num.toNat : ℝ) < (2 : ℝ) ^ (Nat.log2 x.num.toNat + 1) := by exact_mod_cast hlogN_hi
      simpa [pow_succ, mul_comm] using this
    have h3 : (1 / 2 : ℝ) < (2 : ℝ) ^ (Nat.log2 x.den) / (x.den : ℝ) := by
      rw [div_lt_div_iff₀ (by norm_num) (by exact_mod_cast hdenPos), one_mul]
      have : (x.den : ℝ) < (2 : ℝ) ^ (Nat.log2 x.den + 1) := by exact_mod_cast hlogD_hi
      simpa [pow_succ, mul_comm] using this
    have h4 : (2 : ℝ) ^ (Nat.log2 x.den) / (x.den : ℝ) ≤ 1 := by
      rw [div_le_one (by exact_mod_cast hdenPos)]; exact_mod_cast hlogD_lo
    rw [hm0Eq]
    constructor <;> nlinarith
  have hm0_hi : m0 < 2 := by exact_mod_cast hm0_real.2
  have hfrexp : frexpExp x = if m0 < 1 then k0 - 1 else if 2 ≤ m0 then k0 + 1 else k0 := rfl
  rw [hfrexp]
  split_ifs with hlt hge
  · have heq : (x * twoPowInt (-(k0 - 1)) : ℝ) = (m0 : ℝ) * 2 := by
      simp only [m0, Rat.cast_mul, twoPowInt_cast]
      rw [show -(k0 - 1) = -k0 + 1 by ring, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
      ring
    have hlo' : (1 : ℝ) ≤ (x * twoPowInt (-(k0 - 1)) : ℝ) := by rw [heq]; linarith [hm0_real.1]
    have hhi' : (x * twoPowInt (-(k0 - 1)) : ℝ) < 2 := by
      rw [heq]; have : (m0 : ℝ) < 1 := by exact_mod_cast hlt
      linarith
    exact ⟨by exact_mod_cast hlo', by exact_mod_cast hhi'⟩
  · exfalso; linarith
  · exact ⟨le_of_not_gt hlt, lt_of_not_ge hge⟩

private theorem seriesOrder_pos (prec : ℕ) : 0 < seriesOrder prec := by
  unfold seriesOrder; split_ifs <;> omega

theorem logRat_contains (x : ℚ) (hx : 0 < x) (prec : ℕ := defaultPrec) :
    (logRat x prec).Contains (Real.log (x : ℝ)) := by
  unfold logRat
  rw [ite_eq_right (not_le.mpr hx)]
  dsimp only
  set nTerms := seriesOrder prec
  set k := frexpExp x
  set m := x * twoPowInt (-k)
  set mLo := max 1 (floorDyadic (prec + 4) m)
  set mHi := min 2 (ceilDyadic (prec + 4) m)
  have hm := frexpExp_spec x hx
  have hmLo : mLo ≤ m := max_le hm.1 (floorDyadic_le _ m)
  have hmHi : m ≤ mHi := le_min (le_of_lt hm.2) (le_ceilDyadic _ m)
  have hmLo1 : 1 ≤ mLo := le_max_left _ _
  have hmLo2 : mLo ≤ 2 := le_trans hmLo (le_of_lt hm.2)
  have hmHi1 : 1 ≤ mHi := le_trans hm.1 hmHi
  have hmHi2 : mHi ≤ 2 := min_le_left _ _
  have h1 := logUnitRat_contains mLo hmLo1 hmLo2 nTerms prec
  have h2 := logUnitRat_contains mHi hmHi1 hmHi2 nTerms prec
  have hhiEq : (if mLo == mHi then (logUnitRat mLo nTerms prec).hi else (logUnitRat mHi nTerms prec).hi) =
      (logUnitRat mHi nTerms prec).hi := by
    split_ifs with heq
    · rw [beq_iff_eq.mp heq]
    · rfl
  rw [hhiEq]
  have hlogM : (⟨(logUnitRat mLo nTerms prec).lo,
      (logUnitRat mHi nTerms prec).hi⟩ : Interval).Contains
      (Real.log (m : ℝ)) := by
    refine ⟨le_trans h1.1 (Real.log_le_log (by positivity) (by exact_mod_cast hmLo)),
            le_trans (Real.log_le_log (by exact_mod_cast (lt_of_lt_of_le zero_lt_one hm.1))
              (by exact_mod_cast hmHi)) h2.2⟩
  have hkLn2 : (if 0 ≤ k then Interval.scaleNonneg (k : ℚ) ln2
      else Interval.neg (Interval.scaleNonneg ((-k : ℤ) : ℚ) ln2)).Contains ((k : ℝ) * Real.log 2) := by
    split_ifs with hk
    · have hk' : (0 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
      simpa using ln2_contains.scaleNonneg hk'
    · have hk' : (0 : ℚ) ≤ ((-k : ℤ) : ℚ) := by exact_mod_cast (show (0 : ℤ) ≤ -k by omega)
      have hsc := (ln2_contains.scaleNonneg hk').neg
      simpa [neg_mul] using hsc
  have hlogX : Real.log (x : ℝ) = (k : ℝ) * Real.log 2 + Real.log (m : ℝ) := by
    have hmPos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hm.1)
    have h2kPos : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos (by norm_num) k
    have hxEq : (x : ℝ) = (2 : ℝ) ^ k * (m : ℝ) := by
      simp only [m, Rat.cast_mul, twoPowInt_cast]
      rw [← mul_assoc, mul_comm ((2 : ℝ) ^ k) (x : ℝ), mul_assoc,
          ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_neg_cancel, zpow_zero, mul_one]
    rw [hxEq, Real.log_mul h2kPos.ne' hmPos.ne', Real.log_zpow]
  rw [hlogX]
  exact (hkLn2.add hlogM).roundOut prec

theorem Contains.log {I : Interval} {x : ℝ} (hx : I.Contains x) (hpos : 0 < I.lo)
    (prec : ℕ := defaultPrec) : (Interval.log I prec).Contains (Real.log x) := by
  unfold Interval.log
  rw [ite_eq_right (not_le.mpr hpos)]
  dsimp only
  have hhiEq : (if I.lo == I.hi then (logRat I.lo prec).hi else (logRat I.hi prec).hi) =
      (logRat I.hi prec).hi := by
    split_ifs with heq
    · rw [beq_iff_eq.mp heq]
    · rfl
  rw [hhiEq]
  have hhiPos : 0 < I.hi := lt_of_lt_of_le hpos hx.valid
  have h1 := logRat_contains I.lo hpos prec
  have h2 := logRat_contains I.hi hhiPos prec
  have hloPos : (0 : ℝ) < (I.lo : ℝ) := by exact_mod_cast hpos
  have hxPos : 0 < x := lt_of_lt_of_le hloPos hx.1
  exact ⟨le_trans h1.1 (Real.log_le_log hloPos hx.1),
         le_trans (Real.log_le_log hxPos hx.2) h2.2⟩

theorem Contains.log2 {I : Interval} {x : ℝ} (hx : I.Contains x) (hpos : 0 < I.lo)
    (prec : ℕ := defaultPrec) : (Interval.log2 I prec).Contains (Real.log x / Real.log 2) := by
  unfold Interval.log2
  have hln2Pos : 0 < ln2.lo := by norm_num [ln2]
  exact (hx.log hpos prec).divPos ln2_contains hln2Pos prec

/-! ### `expRat` and `exp` soundness -/

private theorem evalReduced_contains (prec : ℕ) :
    ∀ (halves : ℕ) (a b : ℚ) (x : ℝ),
      (a : ℝ) ≤ x → x ≤ (b : ℝ) →
      |(a : ℝ)| ≤ (2 : ℝ) ^ halves → |(b : ℝ)| ≤ (2 : ℝ) ^ halves →
      (expRat.evalReduced prec a b halves).Contains (Real.exp x) := by
  intro halves
  induction halves with
  | zero =>
    intro a b x hax hxb ha1 hb1
    unfold expRat.evalReduced
    dsimp only
    simp only [pow_zero] at ha1 hb1
    have hhiEq : (if a == b then (expSmallRat a (seriesOrder prec) prec).hi
        else (expSmallRat b (seriesOrder prec) prec).hi) =
        (expSmallRat b (seriesOrder prec) prec).hi := by
      split_ifs with heq
      · rw [beq_iff_eq.mp heq]
      · rfl
    rw [hhiEq]
    have h1 := expSmallRat_contains a ha1 (seriesOrder_pos prec) prec
    have h2 := expSmallRat_contains b hb1 (seriesOrder_pos prec) prec
    exact ⟨le_trans h1.1 (Real.exp_le_exp.mpr hax), le_trans (Real.exp_le_exp.mpr hxb) h2.2⟩
  | succ h ih =>
    intro a b x hax hxb ha hb
    unfold expRat.evalReduced
    dsimp only
    by_cases hsm : ((if 0 ≤ a then a else -a) ≤ 1 / 8 && (if 0 ≤ b then b else -b) ≤ 1 / 8) = true
    · rw [ite_eq_left hsm]
      have hhiEq : (if a == b then (expSmallRat a (seriesOrder prec) prec).hi
          else (expSmallRat b (seriesOrder prec) prec).hi) =
          (expSmallRat b (seriesOrder prec) prec).hi := by
        split_ifs with heq
        · rw [beq_iff_eq.mp heq]
        · rfl
      rw [hhiEq]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hsm
      have ha1 : |(a : ℝ)| ≤ 1 := by
        have hma : (if 0 ≤ a then a else -a) ≤ 1 / 8 := hsm.1
        have : |(a : ℝ)| ≤ (1 / 8 : ℝ) := by
          split_ifs at hma with hs
          · rw [abs_of_nonneg (by exact_mod_cast hs)]
            have h' := (Rat.cast_le (K := ℝ)).mpr hma
            norm_num at h' ⊢; exact h'
          · rw [abs_of_nonpos (by exact_mod_cast (le_of_not_ge hs))]
            have h' := (Rat.cast_le (K := ℝ)).mpr hma
            norm_num at h' ⊢; exact h'
        linarith
      have hb1 : |(b : ℝ)| ≤ 1 := by
        have hmb : (if 0 ≤ b then b else -b) ≤ 1 / 8 := hsm.2
        have : |(b : ℝ)| ≤ (1 / 8 : ℝ) := by
          split_ifs at hmb with hs
          · rw [abs_of_nonneg (by exact_mod_cast hs)]
            have h' := (Rat.cast_le (K := ℝ)).mpr hmb
            norm_num at h' ⊢; exact h'
          · rw [abs_of_nonpos (by exact_mod_cast (le_of_not_ge hs))]
            have h' := (Rat.cast_le (K := ℝ)).mpr hmb
            norm_num at h' ⊢; exact h'
        linarith
      have h1 := expSmallRat_contains a ha1 (seriesOrder_pos prec) prec
      have h2 := expSmallRat_contains b hb1 (seriesOrder_pos prec) prec
      exact ⟨le_trans h1.1 (Real.exp_le_exp.mpr hax), le_trans (Real.exp_le_exp.mpr hxb) h2.2⟩
    · rw [ite_eq_right hsm]
      have ha' : |((a / 2 : ℚ) : ℝ)| ≤ (2 : ℝ) ^ h := by
        rw [Rat.cast_div, Rat.cast_ofNat, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
        simpa [pow_succ] using ha
      have hb' : |((b / 2 : ℚ) : ℝ)| ≤ (2 : ℝ) ^ h := by
        rw [Rat.cast_div, Rat.cast_ofNat, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
        simpa [pow_succ] using hb
      have hsub := ih (a / 2) (b / 2) (x / 2) (by push_cast; linarith) (by push_cast; linarith) ha' hb'
      have hsq := hsub.mulRound hsub prec
      have hexp : Real.exp (x / 2) * Real.exp (x / 2) = Real.exp x := by
        rw [← Real.exp_add]; ring_nf
      rw [hexp] at hsq
      exact hsq

theorem expRat_contains (x : ℚ) (hx : |(x : ℝ)| ≤ 1000000) (prec : ℕ := defaultPrec) :
    (expRat x prec).Contains (Real.exp (x : ℝ)) := by
  unfold expRat
  set k : ℤ := ratFloor (x / ln2.hi)
  set kLn2I : Interval := if 0 ≤ k then Interval.scaleNonneg (k : ℚ) ln2
    else Interval.neg (Interval.scaleNonneg ((-k : ℤ) : ℚ) ln2)
  set rI : Interval := Interval.sub (point x) kLn2I
  set rRounded : Interval := rI.roundOut (prec + 4)
  have hkLn2 : kLn2I.Contains ((k : ℝ) * Real.log 2) := by
    dsimp only [kLn2I]
    split_ifs with hk
    · have hk' : (0 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
      simpa using ln2_contains.scaleNonneg hk'
    · have hk' : (0 : ℚ) ≤ ((-k : ℤ) : ℚ) := by exact_mod_cast (show (0 : ℤ) ≤ -k by omega)
      have hsc := (ln2_contains.scaleNonneg hk').neg
      simpa [neg_mul] using hsc
  have hrI : rRounded.Contains ((x : ℝ) - (k : ℝ) * Real.log 2) :=
    ((point_contains x).sub hkLn2).roundOut (prec + 4)
  have hbound : |(rRounded.lo : ℝ)| ≤ (2 : ℝ) ^ (20 : ℕ) ∧ |(rRounded.hi : ℝ)| ≤ (2 : ℝ) ^ (20 : ℕ) := by
    have hk_le : (k : ℝ) ≤ (x : ℝ) / (ln2.hi : ℝ) := by exact_mod_cast ratFloor_le (x / ln2.hi)
    have hk_gt : (x : ℝ) / (ln2.hi : ℝ) - 1 < (k : ℝ) := by
      have h1 : (x : ℝ) / (ln2.hi : ℝ) < (k : ℝ) + 1 := by
        exact_mod_cast lt_ratFloor_add_one (x / ln2.hi)
      linarith
    have hln2_hi : (ln2.hi : ℝ) = 6931471808 / 10000000000 := by norm_num [ln2]
    have hln2_lo : (ln2.lo : ℝ) = 6931471803 / 10000000000 := by norm_num [ln2]
    have hxabs : -(1000000 : ℝ) ≤ (x : ℝ) ∧ (x : ℝ) ≤ 1000000 := abs_le.mp hx
    have hk_abs : -(1500000 : ℝ) ≤ (k : ℝ) ∧ (k : ℝ) ≤ 1500000 := by
      constructor
      · have : -(1000000 : ℝ) / (6931471808 / 10000000000 : ℝ) ≤ (x : ℝ) / (ln2.hi : ℝ) := by
          rw [hln2_hi]; apply div_le_div_of_nonneg_right hxabs.1 (by norm_num)
        linarith
      · have : (x : ℝ) / (ln2.hi : ℝ) ≤ (1000000 : ℝ) / (6931471808 / 10000000000 : ℝ) := by
          rw [hln2_hi]; apply div_le_div_of_nonneg_right hxabs.2 (by norm_num)
        linarith
    have hpow_ge1 : (1 : ℚ) ≤ ((2 ^ (prec + 4) : ℕ) : ℚ) := by
      exact_mod_cast Nat.one_le_pow (prec + 4) 2 (by omega)
    have hinv_le1 : 1 / ((2 ^ (prec + 4) : ℕ) : ℚ) ≤ 1 := by
      rw [div_le_one (by positivity)]; exact hpow_ge1
    have hr_lo_ge : (rI.lo : ℝ) - 1 ≤ (rRounded.lo : ℝ) := by
      have h1 := sub_inv_twoPow_lt_floorDyadic (prec + 4) rI.lo
      have h2 : rI.lo - 1 ≤ floorDyadic (prec + 4) rI.lo := by linarith
      exact_mod_cast h2
    have hr_hi_le : (rRounded.hi : ℝ) ≤ (rI.hi : ℝ) + 1 := by
      have h1 := ceilDyadic_lt_add_inv_twoPow (prec + 4) rI.hi
      have h2 : ceilDyadic (prec + 4) rI.hi ≤ rI.hi + 1 := by linarith
      exact_mod_cast h2
    have hrI_bounds : -(10 : ℝ) ≤ (rI.lo : ℝ) ∧ (rI.hi : ℝ) ≤ 10 := by
      have hlo_eq : (rI.lo : ℝ) = (x : ℝ) - (kLn2I.hi : ℝ) := by simp [rI, Interval.sub, point]
      have hhi_eq : (rI.hi : ℝ) = (x : ℝ) - (kLn2I.lo : ℝ) := by simp [rI, Interval.sub, point]
      have hln2_hi_pos : (0 : ℝ) < (ln2.hi : ℝ) := by linarith [hln2_hi]
      have hkx_le : (k : ℝ) * (ln2.hi : ℝ) ≤ (x : ℝ) := (le_div_iff₀ hln2_hi_pos).mp hk_le
      have hkx_gt : (x : ℝ) - (ln2.hi : ℝ) < (k : ℝ) * (ln2.hi : ℝ) := by
        have h := (sub_lt_iff_lt_add.mp hk_gt)
        have h' := (div_lt_iff₀ hln2_hi_pos).mp h
        linarith
      rw [hlo_eq, hhi_eq]
      dsimp only [kLn2I]
      split_ifs with hk
      · simp only [Interval.scaleNonneg, Rat.cast_mul, Rat.cast_intCast]
        have hk0 : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        constructor <;> nlinarith [hln2_hi, hln2_lo, hkx_le, hkx_gt, hk_abs.1, hk_abs.2]
      · simp only [Interval.neg, Interval.scaleNonneg, Rat.cast_neg, Rat.cast_mul, Rat.cast_intCast]
        have hk0 : (k : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hk)
        have hnk : ((-k : ℤ) : ℝ) = -(k : ℝ) := by push_cast; ring
        rw [hnk]
        constructor <;> nlinarith [hln2_hi, hln2_lo, hkx_le, hkx_gt, hk_abs.1, hk_abs.2]
    have hlo_le_hi : (rRounded.lo : ℝ) ≤ (rRounded.hi : ℝ) := by exact_mod_cast hrI.valid
    constructor
    · rw [abs_le]; constructor <;> linarith [hrI_bounds.1, hrI_bounds.2, hr_lo_ge, hr_hi_le, hlo_le_hi]
    · rw [abs_le]; constructor <;> linarith [hrI_bounds.1, hrI_bounds.2, hr_lo_ge, hr_hi_le, hlo_le_hi]
  have hexpR := evalReduced_contains prec 20 rRounded.lo rRounded.hi
    ((x : ℝ) - (k : ℝ) * Real.log 2) hrI.1 hrI.2 hbound.1 hbound.2
  have hscalePos : (0 : ℝ) < (twoPowInt k : ℝ) := by
    rw [twoPowInt_cast]; exact zpow_pos (by norm_num) k
  have hscaled : (⟨max 0 (twoPowInt k * (expRat.evalReduced prec rRounded.lo rRounded.hi 20).lo),
      twoPowInt k * (expRat.evalReduced prec rRounded.lo rRounded.hi 20).hi⟩ : Interval).Contains
      (Real.exp (x : ℝ)) := by
    have hexpSplit : Real.exp (x : ℝ) = (twoPowInt k : ℝ) * Real.exp ((x : ℝ) - (k : ℝ) * Real.log 2) := by
      rw [twoPowInt_cast, show (2 : ℝ) ^ k = Real.exp ((k : ℝ) * Real.log 2) by
        rw [← Real.rpow_intCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]]
      rw [← Real.exp_add]; ring_nf
    refine ⟨?_, ?_⟩
    · simp only [Rat.cast_max, Rat.cast_zero, Rat.cast_mul]
      exact max_le (Real.exp_pos _).le (by rw [hexpSplit]; exact mul_le_mul_of_nonneg_left hexpR.1 hscalePos.le)
    · simp only [Rat.cast_mul]
      rw [hexpSplit]
      exact mul_le_mul_of_nonneg_left hexpR.2 hscalePos.le
  exact hscaled.roundOut prec

theorem floorDyadic_nonneg (prec : ℕ) {q : ℚ} (hq : 0 ≤ q) : 0 ≤ floorDyadic prec q := by
  unfold floorDyadic
  dsimp only
  have hnum : (0 : ℤ) ≤ q.num := Rat.num_nonneg.mpr hq
  have hmul : (0 : ℤ) ≤ q.num * ((2 ^ prec : ℕ) : ℤ) := mul_nonneg hnum (Int.natCast_nonneg _)
  have hfdiv : (0 : ℤ) ≤ Int.fdiv (q.num * ((2 ^ prec : ℕ) : ℤ)) (q.den : ℤ) :=
    Int.fdiv_nonneg hmul (Int.natCast_nonneg _)
  have hfdivQ : (0 : ℚ) ≤ (Int.fdiv (q.num * ((2 ^ prec : ℕ) : ℤ)) (q.den : ℤ) : ℚ) := by
    exact_mod_cast hfdiv
  exact div_nonneg hfdivQ (Nat.cast_nonneg _)

theorem expRat_lo_nonneg (x : ℚ) (prec : ℕ := defaultPrec) : 0 ≤ (expRat x prec).lo := by
  unfold expRat roundOut
  dsimp only
  exact floorDyadic_nonneg prec (le_max_left 0 _)

theorem exp_lo_nonneg (I : Interval) (prec : ℕ := defaultPrec) : 0 ≤ (Interval.exp I prec).lo :=
  expRat_lo_nonneg I.lo prec

theorem pow2_lo_nonneg (I : Interval) (prec : ℕ := defaultPrec) : 0 ≤ (Interval.pow2 I prec).lo :=
  exp_lo_nonneg _ prec

theorem Contains.exp {I : Interval} {x : ℝ} (hx : I.Contains x)
    (hlo : |(I.lo : ℝ)| ≤ 1000000) (hhi : |(I.hi : ℝ)| ≤ 1000000)
    (prec : ℕ := defaultPrec) : (Interval.exp I prec).Contains (Real.exp x) := by
  unfold Interval.exp
  dsimp only
  have hhiEq : (if I.lo == I.hi then (expRat I.lo prec).hi else (expRat I.hi prec).hi) =
      (expRat I.hi prec).hi := by
    split_ifs with heq
    · rw [beq_iff_eq.mp heq]
    · rfl
  rw [hhiEq]
  have h1 := expRat_contains I.lo hlo prec
  have h2 := expRat_contains I.hi hhi prec
  exact ⟨le_trans h1.1 (Real.exp_le_exp.mpr hx.1), le_trans (Real.exp_le_exp.mpr hx.2) h2.2⟩

theorem Contains.pow2 {I : Interval} {x : ℝ} (hx : I.Contains x)
    (prec : ℕ := defaultPrec)
    (hlo : |((Interval.mulRound I ln2 prec).lo : ℝ)| ≤ 1000000)
    (hhi : |((Interval.mulRound I ln2 prec).hi : ℝ)| ≤ 1000000) :
    (Interval.pow2 I prec).Contains ((2 : ℝ) ^ x) := by
  unfold Interval.pow2
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
  exact (hx.mulRound ln2_contains prec).exp hlo hhi prec

end FormalProof4FHE.LWE.Estimator.Interval
