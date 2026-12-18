module

public import FormalProof4FHE.TFHE.GLNoise
public import FormalProof4FHE.TFHE.PBSRows

@[expose] public section

/-!
# Reference moments for the conventional Python estimator

Keep the mean and centered variance separate. We derive the moment rules
on finite probability spaces, then specialize the algebra to keyvariation.py
and clpx.py. The formulas model uncorrelated sums and products whose first
two moments factor. Real bootstrapping traces need their own justification
for these hypotheses. The sub-Gaussian checker does not use this model.
-/

namespace FormalProof4FHE.TFHE.PBSCheck.Reference

open Tail

structure Moment where
  mean : ℚ
  variance : ℚ

def Moment.second (x : Moment) := x.variance + x.mean^2

def Moment.add (x y : Moment) : Moment :=
  ⟨x.mean + y.mean, x.variance + y.variance⟩

def Moment.times (x y : Moment) : Moment :=
  ⟨x.mean * y.mean, x.second * y.second - (x.mean * y.mean)^2⟩

def Moment.scale (x : Moment) (a : ℚ) : Moment := ⟨a * x.mean, a^2 * x.variance⟩

def Moment.repeatSum (x : Moment) (n : ℕ) : Moment :=
  ⟨n * x.mean, n * x.variance⟩

section Finite

variable {Ω : Type*} [Fintype Ω]

def avg (X : Ω → ℚ) := (∑ ω, X ω) / Fintype.card Ω

def moment (X : Ω → ℚ) : Moment := ⟨avg X, avg (fun ω => X ω ^ 2) - (avg X)^2⟩

theorem second_moment (X : Ω → ℚ) : (moment X).second = avg (fun ω => X ω ^ 2) := by
  simp [moment, Moment.second]

theorem moment_scale (X : Ω → ℚ) (a : ℚ) :
    moment (fun ω => a * X ω) = (moment X).scale a := by
  simp only [moment, Moment.scale, avg, mul_pow, ← Finset.mul_sum]
  congr 1 <;> ring

theorem moment_add {X Y : Ω → ℚ} (h : avg (fun ω => X ω * Y ω) = avg X * avg Y) :
    moment (fun ω => X ω + Y ω) = (moment X).add (moment Y) := by
  have ha : avg (fun ω => X ω + Y ω) = avg X + avg Y := by
    rw [avg, Finset.sum_add_distrib, add_div]; rfl
  have hb : avg (fun ω => (X ω + Y ω)^2) =
      avg (fun ω => X ω ^ 2) + 2 * (avg X * avg Y) + avg (fun ω => Y ω ^ 2) := by
    rw [← h]
    simp only [avg, add_sq, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  simp only [moment, Moment.add, ha, hb]
  congr 1
  ring

theorem moment_times {X Y : Ω → ℚ}
    (h : avg (fun ω => X ω * Y ω) = avg X * avg Y)
    (h2 : avg (fun ω => X ω ^ 2 * Y ω ^ 2) =
      avg (fun ω => X ω ^ 2) * avg (fun ω => Y ω ^ 2)) :
    moment (fun ω => X ω * Y ω) = (moment X).times (moment Y) := by
  rw [Moment.times, second_moment, second_moment]
  simp only [moment, mul_pow, h, h2]

theorem moment_sum {ι : Type*} [Fintype ι] (X : ι → Ω → ℚ) (m : Moment)
    (hm : ∀ i, moment (X i) = m)
    (hc : ∀ i j, i ≠ j → avg (fun ω => X i ω * X j ω) = avg (X i) * avg (X j)) :
    moment (fun ω => ∑ i, X i ω) = m.repeatSum (Fintype.card ι) := by
  classical
  suffices ∀ s : Finset ι, moment (fun ω => ∑ i ∈ s, X i ω) = m.repeatSum s.card from
    this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [moment, avg, Moment.repeatSum]
  | @insert i s hi ih =>
    have hlin (f : ι → Ω → ℚ) : avg (fun ω => ∑ j ∈ s, f j ω) =
        ∑ j ∈ s, avg (f j) := by
      unfold avg
      rw [Finset.sum_comm, Finset.sum_div]
    have h : avg (fun ω => X i ω * ∑ j ∈ s, X j ω) =
        avg (X i) * avg (fun ω => ∑ j ∈ s, X j ω) := by
      simp only [Finset.mul_sum, hlin]
      exact Finset.sum_congr rfl fun j hj => hc i j (by rintro rfl; contradiction)
    simp only [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
    rw [moment_add h, hm, ih]
    simp only [Moment.add, Moment.repeatSum, Nat.cast_add, Nat.cast_one]
    congr 1 <;> ring

end Finite

/-- Uniform signed digit, including the full-precision case with no low bits. -/
def field (d : ℕ) (i : Fin (2^d)) : ℚ := (i.val:ℚ) - halfStep d

def uniform (d : ℕ) : Moment := ⟨if d = 0 then 0 else -1/2, residual d⟩

private theorem sum_total (f : ℚ → ℚ) (n : ℕ) :
    ∑ i ∈ Finset.range n, f i = GLNoise.total f n := by
  induction n with
  | zero => simp [GLNoise.total]
  | succ n ih => rw [Finset.sum_range_succ, ih, GLNoise.total]

private theorem avg_field {d : ℕ} (hd : 0 < d) (f : ℚ → ℚ) :
    avg (fun i => f (field d i)) =
      GLNoise.average (2^d) (fun v => f (v - ((2^d : ℕ) : ℚ)/2)) := by
  have half : (halfStep d : ℚ) = ((2^d : ℕ) : ℚ)/2 := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    unfold halfStep
    rw [pow_succ, Nat.mul_div_cancel _ (by decide : 0 < 2)]
    push_cast
    ring
  unfold field avg GLNoise.average
  rw [half, Fintype.card_fin, Fin.sum_univ_eq_sum_range
    (fun i => f ((i:ℚ) - ((2^d : ℕ) : ℚ)/2)), sum_total (fun v => f (v - ((2^d : ℕ) : ℚ)/2))]

theorem field_moment (d : ℕ) : moment (field d) = uniform d := by
  by_cases h : d = 0
  · subst d
    norm_num [moment, avg, field, halfStep, uniform, residual]
  have hp : 0 < (2:ℕ)^d := by positivity
  have h1 : avg (field d) = -1/2 := (avg_field (Nat.pos_of_ne_zero h) id).trans (GLNoise.mean _ hp)
  have h2 := (avg_field (Nat.pos_of_ne_zero h) (fun x => x^2)).trans (GLNoise.secondMoment _ hp)
  simp only [moment, uniform, h1, h2, h, ↓reduceIte, residual]
  congr 1
  push_cast
  rw [Nat.mul_comm 2 d, pow_mul]
  ring

/-- The field is the shifted low word, so this also applies to integer
rounding errors whenever that field is uniform. -/
theorem rounding_moment (d : ℕ) :
    moment (fun i : Fin (2^d) => (roundingError i.val d : ℚ)) = uniform d := by
  have ht : halfStep d < 2^d := Nat.div_lt_self (by positivity) (by decide)
  let e : Equiv.Perm (Fin (2^d)) := Equiv.addRight ⟨halfStep d, ht⟩
  have h (i : Fin (2^d)) : (roundingError i.val d : ℚ) = field d (e i) := by
    change _ = field d (i + ⟨halfStep d, ht⟩)
    rw [field, Fin.val_add, roundingError, Int.cast_sub, Int.cast_natCast]
    congr 1
  rw [← field_moment]
  simp only [moment, avg, h, Equiv.sum_comp e (field d), Equiv.sum_comp e (fun i => field d i ^ 2)]

theorem digit_moment (d : ℕ) :
    moment (fun i : Fin (2^d) => (digit d i.val : ℚ)) = uniform d := by
  have h (i : Fin (2^d)) : (digit d i.val : ℚ) = field d i := by
    have he : (i.val:ℤ) < 2^d := by exact_mod_cast i.isLt
    rw [digit, Int.emod_eq_of_lt (by positivity) he, field]
    push_cast
    rfl
  simpa only [h] using (show moment (field d) = uniform d from field_moment d)

def binary : Moment := ⟨1/2, 1/4⟩
def ternary : Moment := ⟨0, 2/3⟩

theorem binary_moment : moment (fun i : Fin 2 => (i.val:ℚ)) = binary := by
  norm_num [moment, avg, Fin.sum_univ_succ, binary]

theorem ternary_moment : moment (fun i : Fin 3 => (i.val:ℚ) - 1) = ternary := by
  norm_num [moment, avg, Fin.sum_univ_succ, ternary]

/-- Full- and subset-switch moments. Each secret is independent of its
rounding residual. Only the copied prefix uses the binary distribution.
The other masks have a centered ternary secret. -/
def switching (p : Params) : Moment :=
  let body := uniform (32 - p.lowBits)
  let shared := (binary.times body).repeatSum (copied p)
  let suffix := (ternary.times (uniform (32-p.ksRows*p.ksBits))).repeatSum (switched p)
  let rows : Moment := ⟨0, p.keySD^2⟩
  (rows.repeatSum (ksTerms p)).add
    (((shared.add suffix).add (body.scale (-1))).scale (1/2^32))

private theorem zero_residual : residual 0 = 0 := by norm_num [residual]

/-- The reference expression charges each copied mask's second moment
instead of its centered variance. The listed correction is zero for the
full-switch Python profile. -/
theorem switching_variance (p : Params) :
    iks p = (switching p).variance +
      (if 32 - p.lowBits = 0 then 0 else (copied p:ℚ) / (16 * 2^64)) := by
  simp only [iks, switching, binary, ternary, uniform, Moment.times, Moment.scale,
    Moment.add, Moment.repeatSum, Moment.second, ksTerms, switched, copied]
  push_cast
  by_cases h : 32 - p.lowBits = 0
  · simp only [h, zero_residual, ↓reduceIte]
    by_cases hs : 32 - p.ksRows*p.ksBits = 0 <;> simp only [hs, ↓reduceIte] <;> ring
  · simp only [h, ↓reduceIte]
    by_cases hs : 32 - p.ksRows*p.ksBits = 0 <;> simp only [hs, ↓reduceIte] <;> ring

theorem switching_mean (p : Params) :
    (switching p).mean = if 32 - p.lowBits = 0 then 0 else
      (1/2 - (copied p:ℚ)/4) / 2^32 := by
  simp only [switching, binary, ternary, uniform, Moment.times, Moment.scale,
    Moment.add, Moment.repeatSum]
  split_ifs <;> ring

/-- Python's single-lane CLPX address approximation uses a centered
continuous rounding model. The centered binary multiplier has variance 1/4. -/
def addressTerms (n : ℕ) (r : Moment) : Moment :=
  let centeredBit : Moment := ⟨0,1/4⟩
  ((centeredBit.times r).repeatSum n).add (r.scale (-1))

theorem address_continuous (p : Params) :
    (addressTerms p.n ⟨0,1/(12 * 2048^2)⟩).variance = address p := by
  unfold addressTerms address
  dsimp only [Moment.times, Moment.repeatSum, Moment.add, Moment.scale, Moment.second]
  ring

/-- Ideal independent *discrete* residuals, before the integer correction
remainder. The discrepancy is exact, even when the torus is narrow. -/
def addressDiscrete (p : Params) : Moment :=
  (addressTerms p.n (uniform (p.lowBits-11))).scale (1/2^p.lowBits)

theorem address_discrete (p : Params) (h : 12 ≤ p.lowBits) :
    (addressDiscrete p).second = address p + (1+(p.n:ℚ)/4)/(6 * (2^p.lowBits)^2) := by
  have hd : p.lowBits-11 ≠ 0 := by omega
  have he : (2:ℚ)^p.lowBits = 2048 * 2^(p.lowBits-11) := by
    conv_lhs => rw [show p.lowBits = 11 + (p.lowBits - 11) by omega, pow_add]
    norm_num
  simp only [addressDiscrete, addressTerms, uniform, residual, Moment.second, Moment.times,
    Moment.add, Moment.scale, Moment.repeatSum, address, hd, ↓reduceIte]
  rw [he, Nat.mul_comm 2 (p.lowBits-11), pow_mul]
  field_simp
  ring

/-- Conventional cmuxnoisecalc with equal levels in the two components,
one auxiliary limb, ternary coefficients and a binary selector. The
selected error already in the accumulator is outside this increment. -/
def cmuxStep (p : Params) : Moment :=
  let digit := uniform p.bgBits
  let row := digit.times ⟨0,p.bkSD^2⟩
  let r := uniform (32-p.levels*p.bgBits)
  let projection := ((ternary.times r).repeatSum 1024).add (r.scale (-1))
  (row.repeatSum (2*p.levels*1024)).add ((binary.times projection).scale (1/2^32))

theorem cmux_variance (p : Params) (hg : 0 < p.bgBits) (hl : p.levels*p.bgBits < 32) :
    (cmuxStep p).variance = cmux p := by
  have hd : 32 - p.levels*p.bgBits ≠ 0 := by omega
  simp only [cmuxStep, cmux, cmuxRows, projectionVariance, ternary, binary, uniform, Moment.times, Moment.add,
    Moment.scale, Moment.repeatSum, Moment.second, hg.ne', hd, ↓reduceIte, residual]
  push_cast
  ring

theorem cmux_second (p : Params) (hg : 0 < p.bgBits) (hl : p.levels*p.bgBits < 32) :
    (cmuxStep p).second = cmux p + 1/(16 * 2^64) := by
  rw [Moment.second, cmux_variance p hg hl]
  have hd : 32 - p.levels*p.bgBits ≠ 0 := by omega
  simp only [cmuxStep, ternary, binary, uniform, Moment.times, Moment.add,
    Moment.scale, Moment.repeatSum, hg.ne', hd, ↓reduceIte]
  ring

theorem switching_mse (p : Params) : (switching p).second ≤ iksMSE p := by
  have hc : (if p.subset then (p.n:ℚ) else 0) = (copied p:ℚ) := by
    unfold copied
    split <;> simp_all
  unfold iksMSE
  rw [hc, switching_variance, Moment.second, switching_mean]
  split_ifs <;> linarith [Nat.cast_nonneg (α := ℚ) (copied p)]

section Errors

variable {Ω : Type*} [Fintype Ω]

private theorem avg_mono {X Y : Ω → ℚ} (h : ∀ ω, X ω ≤ Y ω) :
    avg X ≤ avg Y :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ => h ω) (by positivity)

/-- C is the leftover from using integer division on the sum of mask
residuals. Its dependence on the other terms can be arbitrary. -/
theorem address_mse [Nonempty Ω] (p : Params) (hp : 12 ≤ p.lowBits)
    (X C : Ω → ℚ) (hx : moment X = addressDiscrete p)
    (hc : ∀ ω, |C ω| ≤ 1 / (2 * 2^p.lowBits)) :
    (moment (fun ω => X ω + C ω)).second ≤ addressMSE p := by
  let b := (257:ℚ) / (4 * (2^p.lowBits)^2)
  have h (ω : Ω) : (X ω + C ω)^2 ≤ 257/256 * (X ω)^2 + b := by
    have hs := sq_le_sq.mpr ((hc ω).trans (le_abs_self _))
    have hb : 257 * (1 / (2 * (2:ℚ)^p.lowBits))^2 = b := by unfold b; ring
    nlinarith [sq_nonneg (X ω - 256 * C ω)]
  rw [second_moment]
  refine (avg_mono h).trans_eq ?_
  have he : avg (fun ω => 257/256 * (X ω)^2 + b) =
      257/256 * avg (fun ω => (X ω)^2) + b := by
    have hn : (Fintype.card Ω : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp only [avg, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    field_simp
  rw [he, ← second_moment, hx, address_discrete p hp]
  rfl

/-- For any fixed signs of the negacyclic projection, the body and the
binary prefix can contribute a bias. A centered ternary suffix adds none. -/
theorem shared_bias (p : Params) (body : ℚ) (sign : Fin p.n → ℚ)
    (hb : |body| ≤ 1) (hs : ∀ i, |sign i| ≤ 1) :
    |body * (-1/2) + ∑ i, sign i * (-1/4)| ≤ 1/2 + (p.n:ℚ)/4 := by
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    norm_num
    linarith
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h (i : Fin p.n) : |sign i * (-1/4)| ≤ 1/4 := by
      rw [abs_mul]
      norm_num
      linarith [hs i]
    refine (Finset.sum_le_sum (fun i _ => h i)).trans_eq ?_
    simp
    ring

theorem shared_variance (p : Params) (hn : p.n ≤ 1024) (hl : p.levels*p.bgBits < 32) :
    let r := uniform (32-p.levels*p.bgBits)
    r.variance + (p.n:ℚ) * (binary.times r).variance +
      ((1024-p.n:ℕ):ℚ) * (ternary.times r).variance ≤ projectionVariance p := by
  have hd : 32 - p.levels*p.bgBits ≠ 0 := by omega
  have hr : 0 ≤ residual (32 - p.levels*p.bgBits) := by
    unfold residual
    exact div_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) (by norm_num)
  simp only [uniform, hd, ↓reduceIte, ternary, binary, Moment.times, Moment.second,
    projectionVariance, Nat.cast_sub hn, Nat.cast_ofNat]
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℚ) p.n) hr]

/-- The selector may share a key bit with the projection. R is the
normalized row contribution, D the projection in high integer units.
Their mixed moment after selection must be nonpositive. -/
theorem shared_cmux_mse (p : Params) (hp : p.subset = true) (R D S : Ω → ℚ)
    (hs : ∀ ω, |S ω| ≤ 1) (hr : (moment R).second ≤ cmuxRows p)
    (hd : (moment D).variance ≤ projectionVariance p)
    (hb : |(moment D).mean| ≤ 1/2 + (p.n:ℚ)/4)
    (hmix : avg (fun ω => R ω * (S ω * D ω / 2^32)) ≤ 0) :
    (moment (fun ω => R ω + S ω * D ω / 2^32)).second ≤ cmuxMSE p := by
  let Y := fun ω => S ω * D ω / 2^32
  have hy (ω : Ω) : Y ω ^ 2 ≤ D ω ^ 2 / 2^64 := by
    have h := sq_le_sq.mpr ((hs ω).trans (le_abs_self _))
    unfold Y
    rw [div_pow, mul_pow, ← pow_mul]
    exact div_le_div_of_nonneg_right
      (by nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg (D ω))]) (by positivity)
  have hD : avg (fun ω => D ω ^ 2) ≤ projectionVariance p + (1/2 + (p.n:ℚ)/4)^2 := by
    rw [← second_moment]
    exact add_le_add hd (sq_le_sq.mpr (hb.trans (le_abs_self _)))
  have hY : avg (fun ω => Y ω ^ 2) ≤
      (projectionVariance p + (1/2 + (p.n:ℚ)/4)^2) / 2^64 := by
    have h := avg_mono hy
    have he : avg (fun ω => D ω ^ 2 / 2^64) = avg (fun ω => D ω ^ 2) / 2^64 := by
      rw [avg, avg, ← Finset.sum_div]
      ring
    rw [he] at h
    exact h.trans (div_le_div_of_nonneg_right hD (by positivity))
  have he : avg (fun ω => (R ω + Y ω)^2) =
      avg (fun ω => R ω ^ 2) + 2 * avg (fun ω => R ω * Y ω) + avg (fun ω => Y ω ^ 2) := by
    simp only [avg, add_sq, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  rw [second_moment] at hr ⊢
  simp only [cmuxMSE, hp, ↓reduceIte]
  change avg (fun ω => (R ω + Y ω)^2) ≤ _
  change avg (fun ω => R ω * Y ω) ≤ 0 at hmix
  rw [he]
  exact add_le_add (by linarith) hY

end Errors
end FormalProof4FHE.TFHE.PBSCheck.Reference
