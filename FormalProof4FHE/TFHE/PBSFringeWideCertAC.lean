module
public import FormalProof4FHE.TFHE.PBSFringeWideCertLF
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.FringeWide
open Double Triple.Dormant Fiber Smooth Rectangle Exposure

/-!
# Kernel-checked `AngleCount` collision certificates for `r = 4`, `r ≥ 6`, `r = 2 + loop`, and `r = 3 + loop`

Proves exact rational bounds (at existing `W = 22272`, `±98` widening, time-domain nonnegativity):
- `r = 4` (2-digit deduplicated `Sym^4`, 3-piece exact Faulhaber): `≤ 1 / 2^3311`.
- `r ≥ 6` (2-digit deduplicated `Sym^6`, 3-piece exact Faulhaber): `≤ 1 / 2^3507`.
  (Together with Cauchy-Schwarz, `r = 5` gets `sqrt(1/2^3311 * 1/2^3507) = 1 / 2^3409`!)
- `r = 2 + loop` (NO-MIN `12×12` 1-digit max, `K = 64, M = 16`): `≤ 1 / 2^3298`.
- `r = 3 + loop` (NO-MIN `12×12` symmetric 1-digit max, `K = 16, M = 8`): `≤ 1 / 2^4071`.
-/

/-! ## Section 1: Exact Faulhaber sums `∑_{k=0}^{n-1} k^p` for `p = 0..6` and `List ℚ` polynomials -/

def faulhaber (n p : ℕ) : ℕ :=
  match p with
  | 0 => n
  | 1 => n * (n - 1) / 2
  | 2 => n * (n - 1) * (2 * n - 1) / 6
  | 3 => (n * (n - 1) / 2) ^ 2
  | 4 => n * (n - 1) * (2 * n - 1) * (3 * n * n - 3 * n - 1) / 30
  | 5 => n * n * (n - 1) * (n - 1) * (2 * n * n - 2 * n - 1) / 12
  | 6 => n * (n - 1) * (2 * n - 1) * (3 * n ^ 3 * (n - 2) + 3 * n + 1) / 42
  | _ => 0

theorem sum_range_pow_one (n : ℕ) : 2 * ∑ k ∈ Finset.range n, k = n * (n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    cases n with
    | zero => simp
    | succ m => simp only [Nat.add_sub_cancel]; ring

theorem sum_range_pow_two (n : ℕ) : 6 * ∑ k ∈ Finset.range n, k ^ 2 = n * (n - 1) * (2 * n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    cases n with
    | zero => simp
    | succ m =>
      have h1 : m + 1 - 1 = m := by omega
      have h2 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
      have h3 : m + 1 + 1 - 1 = m + 1 := by omega
      have h4 : 2 * (m + 1 + 1) - 1 = 2 * m + 3 := by omega
      rw [h1, h2, h3, h4]
      ring

theorem sum_range_pow_three (n : ℕ) : 4 * ∑ k ∈ Finset.range n, k ^ 3 = (n * (n - 1)) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    cases n with
    | zero => simp
    | succ m =>
      have h1 : m + 1 - 1 = m := by omega
      have h3 : m + 1 + 1 - 1 = m + 1 := by omega
      rw [h1, h3]
      ring

theorem sum_range_pow_four (n : ℕ) :
    30 * ∑ k ∈ Finset.range n, k ^ 4 = n * (n - 1) * (2 * n - 1) * (3 * n * n - 3 * n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    cases n with
    | zero => simp
    | succ m =>
      have h1 : m + 1 - 1 = m := by omega
      have h2 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
      have h3 : m + 1 + 1 - 1 = m + 1 := by omega
      have h4 : 2 * (m + 1 + 1) - 1 = 2 * m + 3 := by omega
      have h5a : 3 * (m + 1) * (m + 1) = 3 * m * m + 6 * m + 3 := by ring
      have h5 : 3 * (m + 1) * (m + 1) - 3 * (m + 1) - 1 = 3 * m * m + 3 * m - 1 := by omega
      have h6a : 3 * (m + 1 + 1) * (m + 1 + 1) = 3 * m * m + 12 * m + 12 := by ring
      have h6 : 3 * (m + 1 + 1) * (m + 1 + 1) - 3 * (m + 1 + 1) - 1 = 3 * m * m + 9 * m + 5 := by omega
      rw [h1, h2, h3, h4, h5, h6]
      cases m with
      | zero => decide
      | succ k =>
        have h7a : 3 * (k + 1) * (k + 1) = 3 * k * k + 6 * k + 3 := by ring
        have h7 : 3 * (k + 1) * (k + 1) + 3 * (k + 1) - 1 = 3 * k * k + 9 * k + 5 := by omega
        rw [h7]
        ring

theorem sum_range_pow_five (n : ℕ) :
    12 * ∑ k ∈ Finset.range n, k ^ 5 =
      n * n * (n - 1) * (n - 1) * (2 * n * n - 2 * n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    cases n with
    | zero => simp
    | succ m =>
      cases m with
      | zero => decide
      | succ k =>
        have h1 : k + 2 - 1 = k + 1 := by omega
        have h2 : k + 3 - 1 = k + 2 := by omega
        have h3a : 2 * (k + 2) * (k + 2) = 2 * k * k + 8 * k + 8 := by ring
        have h3b : 2 * (k + 2) = 2 * k + 4 := by ring
        have h3 : 2 * (k + 2) * (k + 2) - 2 * (k + 2) - 1 = 2 * k * k + 6 * k + 3 := by omega
        have h4a : 2 * (k + 3) * (k + 3) = 2 * k * k + 12 * k + 18 := by ring
        have h4b : 2 * (k + 3) = 2 * k + 6 := by ring
        have h4 : 2 * (k + 3) * (k + 3) - 2 * (k + 3) - 1 = 2 * k * k + 10 * k + 11 := by omega
        rw [h1, h2, h3, h4]
        ring

theorem sum_range_pow_six (n : ℕ) :
    42 * ∑ k ∈ Finset.range n, k ^ 6 =
      n * (n - 1) * (2 * n - 1) * (3 * n ^ 3 * (n - 2) + 3 * n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    cases n with
    | zero => simp
    | succ m =>
      cases m with
      | zero => decide
      | succ k =>
        have h1 : k + 2 - 1 = k + 1 := by omega
        have h2 : k + 2 - 2 = k := by omega
        have h3 : 2 * (k + 2) - 1 = 2 * k + 3 := by omega
        have h4 : k + 3 - 1 = k + 2 := by omega
        have h5 : k + 3 - 2 = k + 1 := by omega
        have h6 : 2 * (k + 3) - 1 = 2 * k + 5 := by omega
        rw [h1, h2, h3, h4, h5, h6]
        ring

theorem sum_range_pow_eq_faulhaber (n p : ℕ) (hp : p ≤ 6) :
    (∑ k ∈ Finset.range n, (k : ℝ) ^ p) = (faulhaber n p : ℝ) := by
  have hnat : (∑ k ∈ Finset.range n, k ^ p) = faulhaber n p := by
    interval_cases p
    · simp [faulhaber]
    · have h := sum_range_pow_one n
      have hf : faulhaber n 1 = n * (n - 1) / 2 := rfl
      simp only [pow_one, hf]; omega
    · have h := sum_range_pow_two n
      have hf : faulhaber n 2 = n * (n - 1) * (2 * n - 1) / 6 := rfl
      rw [hf]; omega
    · have h := sum_range_pow_three n
      have h1 := sum_range_pow_one n
      have h2 : 2 * (n * (n - 1) / 2) = n * (n - 1) := by omega
      have h3 : (n * (n - 1) / 2) ^ 2 * 4 = (n * (n - 1)) ^ 2 := by
        calc (n * (n - 1) / 2) ^ 2 * 4 = (2 * (n * (n - 1) / 2)) ^ 2 := by ring
          _ = (n * (n - 1)) ^ 2 := by rw [h2]
      have hf : faulhaber n 3 = (n * (n - 1) / 2) ^ 2 := rfl
      rw [hf]; omega
    · have h := sum_range_pow_four n
      have hf : faulhaber n 4 = n * (n - 1) * (2 * n - 1) * (3 * n * n - 3 * n - 1) / 30 := rfl
      rw [hf]; omega
    · have h := sum_range_pow_five n
      have hf : faulhaber n 5 = n * n * (n - 1) * (n - 1) * (2 * n * n - 2 * n - 1) / 12 := rfl
      rw [hf]; omega
    · have h := sum_range_pow_six n
      have hf : faulhaber n 6 = n * (n - 1) * (2 * n - 1) * (3 * n ^ 3 * (n - 2) + 3 * n + 1) / 42 := rfl
      rw [hf]; omega
  rw [← hnat, Nat.cast_sum]
  exact Finset.sum_congr rfl fun k _ => by simp

def sumPowShift (a b p : ℕ) : ℕ := faulhaber b p - faulhaber a p

theorem sum_Ico_pow_eq (a b p : ℕ) (hab : a ≤ b) (hp : p ≤ 6) :
    (∑ k ∈ Finset.Ico a b, (k : ℝ) ^ p) = (sumPowShift a b p : ℝ) := by
  have hsplit : (∑ k ∈ Finset.range a, (k : ℝ) ^ p) + (∑ k ∈ Finset.Ico a b, (k : ℝ) ^ p) =
      ∑ k ∈ Finset.range b, (k : ℝ) ^ p := by
    rw [Finset.range_eq_Ico, Finset.range_eq_Ico, Finset.sum_Ico_consecutive _ (Nat.zero_le a) hab]
  rw [sum_range_pow_eq_faulhaber a p hp, sum_range_pow_eq_faulhaber b p hp] at hsplit
  have hle : faulhaber a p ≤ faulhaber b p := by
    have h1 : (faulhaber a p : ℝ) ≤ (faulhaber b p : ℝ) := by
      have hnn : 0 ≤ ∑ k ∈ Finset.Ico a b, (k : ℝ) ^ p := Finset.sum_nonneg fun _ _ => by positivity
      linarith
    exact_mod_cast h1
  unfold sumPowShift
  rw [Nat.cast_sub hle]
  linarith

/-! ### Tiny `List ℚ` univariate polynomial arithmetic for exact rational integration -/

def polyAdd : List ℚ → List ℚ → List ℚ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: polyAdd p q

def polyScale (c : ℚ) (p : List ℚ) : List ℚ :=
  p.map (c * ·)

def polyMul : List ℚ → List ℚ → List ℚ
  | [], _ => []
  | a :: p, q => polyAdd (polyScale a q) (0 :: polyMul p q)

def polyPow (p : List ℚ) : ℕ → List ℚ
  | 0 => [1]
  | k + 1 => polyMul p (polyPow p k)

def polyEval (p : List ℚ) (x : ℝ) : ℝ :=
  p.foldr (fun a acc => (a : ℝ) + x * acc) 0

theorem polyEval_nil (x : ℝ) : polyEval [] x = 0 := rfl
theorem polyEval_cons (a : ℚ) (p : List ℚ) (x : ℝ) :
    polyEval (a :: p) x = (a : ℝ) + x * polyEval p x := rfl

theorem polyEval_add (p q : List ℚ) (x : ℝ) :
    polyEval (polyAdd p q) x = polyEval p x + polyEval q x := by
  induction p generalizing q with
  | nil => simp [polyAdd, polyEval_nil]
  | cons a p ih =>
    cases q with
    | nil => simp [polyAdd, polyEval_nil]
    | cons b q => simp only [polyAdd, polyEval_cons, ih, Rat.cast_add]; ring

theorem polyEval_scale (c : ℚ) (p : List ℚ) (x : ℝ) :
    polyEval (polyScale c p) x = (c : ℝ) * polyEval p x := by
  induction p with
  | nil => simp [polyScale, polyEval_nil]
  | cons a p ih =>
    change polyEval ((c * a) :: polyScale c p) x = (c : ℝ) * polyEval (a :: p) x
    rw [polyEval_cons, polyEval_cons, ih, Rat.cast_mul]
    ring

theorem polyEval_mul (p q : List ℚ) (x : ℝ) :
    polyEval (polyMul p q) x = polyEval p x * polyEval q x := by
  induction p with
  | nil => simp [polyMul, polyEval_nil]
  | cons a p ih =>
    simp only [polyMul, polyEval_add, polyEval_scale, polyEval_cons, Rat.cast_zero, zero_add, ih]
    ring

theorem polyEval_pow (p : List ℚ) (k : ℕ) (x : ℝ) :
    polyEval (polyPow p k) x = (polyEval p x) ^ k := by
  induction k with
  | zero => simp [polyPow, polyEval_cons, polyEval_nil]
  | succ k ih => simp only [polyPow, polyEval_mul, ih, pow_succ']

def polySumIcoAux (a b : ℕ) : ℕ → List ℚ → ℚ
  | _, [] => 0
  | d, c :: p => c * (sumPowShift a b d : ℚ) + polySumIcoAux a b (d + 1) p

def polySumIco (p : List ℚ) (a b : ℕ) : ℚ := polySumIcoAux a b 0 p

theorem sum_Ico_polyEval_aux (a b d : ℕ) (p : List ℚ) (hab : a ≤ b) (hd : d + p.length ≤ 7) :
    (∑ k ∈ Finset.Ico a b, (k : ℝ) ^ d * polyEval p (k : ℝ)) = (polySumIcoAux a b d p : ℝ) := by
  induction p generalizing d with
  | nil => simp [polyEval_nil, polySumIcoAux]
  | cons c p ih =>
    simp only [polyEval_cons, polySumIcoAux, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast]
    have hsplit : (∑ k ∈ Finset.Ico a b, (k : ℝ) ^ d * ((c : ℝ) + (k : ℝ) * polyEval p (k : ℝ))) =
        (c : ℝ) * (∑ k ∈ Finset.Ico a b, (k : ℝ) ^ d) +
        (∑ k ∈ Finset.Ico a b, (k : ℝ) ^ (d + 1) * polyEval p (k : ℝ)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by rw [pow_succ]; ring
    rw [hsplit, sum_Ico_pow_eq a b d hab (by simp at hd; omega),
        ih (d + 1) (by simp at hd; omega)]

theorem sum_Ico_polyEval (a b : ℕ) (p : List ℚ) (hab : a ≤ b) (hp : p.length ≤ 7) :
    (∑ k ∈ Finset.Ico a b, polyEval p (k : ℝ)) = (polySumIco p a b : ℝ) := by
  unfold polySumIco
  have h := sum_Ico_polyEval_aux a b 0 p hab (by omega)
  simpa only [pow_zero, one_mul] using h

/-! ## Section 2: 2-digit deduplicated `Sym^4` (`≤ 1/2^3311`) and `Sym^6` (`≤ 1/2^3507`) certificates -/

def chooseNat (n k : ℕ) : ℤ := (Nat.choose n k : ℤ)

/-- `Sym^d` of a `2×2` integer matrix `M` (scaled by `4^d`). -/
def symEntry (deg : ℕ) (m00 m01 m10 m11 : ℤ) (i j : ℕ) : ℤ :=
  let a := deg - i
  let b := i
  (List.range (a + 1)).foldl (fun acc p =>
    (List.range (b + 1)).foldl (fun acc2 q =>
      if (a - p) + (b - q) = j then
        acc2 + chooseNat a p * chooseNat b q * m00 ^ p * m01 ^ (a - p) * m10 ^ q * m11 ^ (b - q)
      else acc2) acc) 0

def ADegInt (deg i j : ℕ) : ℤ :=
  (List.range 4).foldl (fun acc dr =>
    (List.range 4).foldl (fun acc2 xir =>
      acc2 + symEntry deg (T2Int dr xir 0 0) (T2Int dr xir 0 1)
                          (T2Int dr xir 1 0) (T2Int dr xir 1 1) i j) acc) 0

def stepADeg (deg : ℕ) (v : List ℚ) : List ℚ :=
  let denom : ℚ := (16 * 4 ^ deg : ℕ)
  (List.range (deg + 1)).map fun i =>
    (List.range (deg + 1)).foldl (fun acc j =>
      acc + ((ADegInt deg i j : ℚ) / denom) * v.getD j 0) 0

/-- 5 steps of `A_4` (digits 2..6), leaving digits 0..1 for 2-digit deduplication! -/
def v4Step5 : List ℚ :=
  let v0 := List.replicate 5 (1 : ℚ)
  stepADeg 4 (stepADeg 4 (stepADeg 4 (stepADeg 4 (stepADeg 4 v0))))

/-- 6 steps of `A_6` (digits 1..6), leaving digit 0 for fast 1-digit deduplication! -/
def v6Step6 : List ℚ :=
  let v0 := List.replicate 7 (1 : ℚ)
  stepADeg 6 (stepADeg 6 (stepADeg 6 (stepADeg 6 (stepADeg 6 (stepADeg 6 v0)))))

/-- 1-digit deduplication matrix `S_c` (scaled by 4) for `T_c(q) = T_c(q + 1)` without carry out of digit 0. -/
def SOneInt (dr xir cin cout : ℕ) : ℤ :=
  (List.range 3).foldl (fun acc u =>
    let v1 := u + dr + cin
    let v2 := u + 1 + dr + cin
    if v1 / 4 = cout ∧ v2 / 4 = cout then
      let t1 := digTagNat u ^^^ digTagNat (v1 % 4)
      let t2 := digTagNat (u + 1) ^^^ digTagNat (v2 % 4)
      if t1 = t2 then acc + sign2 xir t1 else acc
    else acc) 0

def piecePoly1 (deg : ℕ) (v6 : List ℚ) (a0p a1p ov0p ov1p : List ℚ) : List ℚ :=
  (List.range 4).foldl (fun acc dr =>
    (List.range 4).foldl (fun acc2 xir =>
      let m00 := (T2Int dr xir 0 0 : ℚ)
      let m01 := (T2Int dr xir 0 1 : ℚ)
      let m10 := (T2Int dr xir 1 0 : ℚ)
      let m11 := (T2Int dr xir 1 1 : ℚ)
      let s00 := (SOneInt dr xir 0 0 : ℚ)
      let s01 := (SOneInt dr xir 0 1 : ℚ)
      let s10 := (SOneInt dr xir 1 0 : ℚ)
      let s11 := (SOneInt dr xir 1 1 : ℚ)
      let w0 := polyScale (1 / 4) (polyAdd (polyAdd (polyScale m00 a0p) (polyScale (-s00) ov0p))
                                           (polyAdd (polyScale m10 a1p) (polyScale (-s10) ov1p)))
      let w1 := polyScale (1 / 4) (polyAdd (polyAdd (polyScale m01 a0p) (polyScale (-s01) ov0p))
                                           (polyAdd (polyScale m11 a1p) (polyScale (-s11) ov1p)))
      (List.range (deg + 1)).foldl (fun acc3 k =>
        let coeff : ℚ := ((Nat.choose deg k : ℚ) / 16) * v6.getD k 0
        polyAdd acc3 (polyScale coeff (polyMul (polyPow w0 (deg - k)) (polyPow w1 k)))) acc2) acc) []

/-- 2-digit packed tag `tag2(x) ∈ {0..15}` and 4-bit sign `sign4(xi, t) ∈ {-1, 1}`. -/
def tag2Nat (x : ℕ) : ℕ :=
  digTagNat (x % 4) + 4 * digTagNat ((x / 4) % 4)

def sign4 (xi t : ℕ) : ℤ :=
  sign2 (xi % 4) (t % 4) * sign2 ((xi / 4) % 4) ((t / 4) % 4)

/-- 2-digit `T2` matrix (scaled by 16): `dr2, xir2 ∈ {0..15}`, `cin, cout ∈ {0, 1}`. -/
def T2TwoInt (dr2 xir2 cin cout : ℕ) : ℤ :=
  (List.range 16).foldl (fun acc u =>
    let v := u + dr2 + cin
    if v / 16 = cout then
      acc + sign4 xir2 (tag2Nat u ^^^ tag2Nat (v % 16))
    else acc) 0

/-- 2-digit deduplication matrix `S_c` (scaled by 16) for `T_c(q) = T_c(q + 1)` without carry out of digit 1. -/
def STwoInt (dr2 xir2 cin cout : ℕ) : ℤ :=
  (List.range 15).foldl (fun acc u =>
    let v1 := u + dr2 + cin
    let v2 := u + 1 + dr2 + cin
    if v1 / 16 = cout ∧ v2 / 16 = cout then
      let t1 := tag2Nat u ^^^ tag2Nat (v1 % 16)
      let t2 := tag2Nat (u + 1) ^^^ tag2Nat (v2 % 16)
      if t1 = t2 then acc + sign4 xir2 t1 else acc
    else acc) 0

def piecePoly2 (deg : ℕ) (v5 : List ℚ) (a0p a1p ov0p ov1p : List ℚ) : List ℚ :=
  (List.range 16).foldl (fun acc dr2 =>
    (List.range 16).foldl (fun acc2 xir2 =>
      let m00 := (T2TwoInt dr2 xir2 0 0 : ℚ)
      let m01 := (T2TwoInt dr2 xir2 0 1 : ℚ)
      let m10 := (T2TwoInt dr2 xir2 1 0 : ℚ)
      let m11 := (T2TwoInt dr2 xir2 1 1 : ℚ)
      let s00 := (STwoInt dr2 xir2 0 0 : ℚ)
      let s01 := (STwoInt dr2 xir2 0 1 : ℚ)
      let s10 := (STwoInt dr2 xir2 1 0 : ℚ)
      let s11 := (STwoInt dr2 xir2 1 1 : ℚ)
      let w0 := polyScale (1 / 16) (polyAdd (polyAdd (polyScale m00 a0p) (polyScale (-s00) ov0p))
                                            (polyAdd (polyScale m10 a1p) (polyScale (-s10) ov1p)))
      let w1 := polyScale (1 / 16) (polyAdd (polyAdd (polyScale m01 a0p) (polyScale (-s01) ov0p))
                                            (polyAdd (polyScale m11 a1p) (polyScale (-s11) ov1p)))
      (List.range (deg + 1)).foldl (fun acc3 k =>
        let coeff : ℚ := ((Nat.choose deg k : ℚ) / 256) * v5.getD k 0
        polyAdd acc3 (polyScale coeff (polyMul (polyPow w0 (deg - k)) (polyPow w1 k)))) acc2) acc) []

def symDegWordBound (deg : ℕ) (v5 : List ℚ) : ℚ :=
  let N : ℕ := 262144; let W : ℕ := 22272; let M : ℕ := 22370; let Wlo : ℕ := 22174
  let Nq : ℚ := N
  let a0p : List ℚ := [((N + M : ℕ) : ℚ) / Nq, -1 / Nq]
  let a1p : List ℚ := [(M : ℚ) / Nq, 1 / Nq]
  let ov0p : List ℚ := [(Wlo : ℚ) / Nq, -1 / Nq]
  let ov1p : List ℚ := [-((N - Wlo : ℕ) : ℚ) / Nq, 1 / Nq]
  let p1 := piecePoly2 deg v5 a0p a1p ov0p [0]
  let p2 := piecePoly2 deg v5 a0p a1p [0] [0]
  let p3 := piecePoly2 deg v5 a0p a1p [0] ov1p
  let main := (polySumIco p1 0 Wlo + polySumIco p2 Wlo (N - Wlo) + polySumIco p3 (N - Wlo) N) / Nq
  let bLo := (piecePoly2 deg v5 [(M : ℚ) / Nq] [((N + W : ℕ) : ℚ) / Nq] [0] [(Wlo : ℚ) / Nq]).getD 0 0
  let bHi := (piecePoly2 deg v5 [((N + W : ℕ) : ℚ) / Nq] [(M : ℚ) / Nq] [(Wlo : ℚ) / Nq] [0]).getD 0 0
  main + ((98 : ℚ) / Nq) * (bLo + bHi)

def sym4WordBound : ℚ := symDegWordBound 4 v4Step5
def sym6WordBound : ℚ :=
  let N : ℕ := 262144; let W : ℕ := 22272; let M : ℕ := 22370; let Wlo : ℕ := 22174
  let Nq : ℚ := N
  let a0p : List ℚ := [((N + M : ℕ) : ℚ) / Nq, -1 / Nq]
  let a1p : List ℚ := [(M : ℚ) / Nq, 1 / Nq]
  let ov0p : List ℚ := [(Wlo : ℚ) / Nq, -1 / Nq]
  let ov1p : List ℚ := [-((N - Wlo : ℕ) : ℚ) / Nq, 1 / Nq]
  let p1 := piecePoly1 6 v6Step6 a0p a1p ov0p [0]
  let p2 := piecePoly1 6 v6Step6 a0p a1p [0] [0]
  let p3 := piecePoly1 6 v6Step6 a0p a1p [0] ov1p
  let main := (polySumIco p1 0 Wlo + polySumIco p2 Wlo (N - Wlo) + polySumIco p3 (N - Wlo) N) / Nq
  let bLo := (piecePoly1 6 v6Step6 [(M : ℚ) / Nq] [((N + W : ℕ) : ℚ) / Nq] [0] [(Wlo : ℚ) / Nq]).getD 0 0
  let bHi := (piecePoly1 6 v6Step6 [((N + W : ℕ) : ℚ) / Nq] [(M : ℚ) / Nq] [(Wlo : ℚ) / Nq] [0]).getD 0 0
  main + ((98 : ℚ) / Nq) * (bLo + bHi)

theorem piecePoly2_len_4 :
    let N : ℕ := 262144; let M : ℕ := 22370; let Wlo : ℕ := 22174; let Nq : ℚ := N
    let a0p : List ℚ := [((N + M : ℕ) : ℚ) / Nq, -1 / Nq]
    let a1p : List ℚ := [(M : ℚ) / Nq, 1 / Nq]
    let ov0p : List ℚ := [(Wlo : ℚ) / Nq, -1 / Nq]
    let ov1p : List ℚ := [-((N - Wlo : ℕ) : ℚ) / Nq, 1 / Nq]
    (piecePoly2 4 v4Step5 a0p a1p ov0p [0]).length ≤ 7 ∧
    (piecePoly2 4 v4Step5 a0p a1p [0] [0]).length ≤ 7 ∧
    (piecePoly2 4 v4Step5 a0p a1p [0] ov1p).length ≤ 7 := by
  decide +kernel

theorem piecePoly1_len_6 :
    let N : ℕ := 262144; let M : ℕ := 22370; let Wlo : ℕ := 22174; let Nq : ℚ := N
    let a0p : List ℚ := [((N + M : ℕ) : ℚ) / Nq, -1 / Nq]
    let a1p : List ℚ := [(M : ℚ) / Nq, 1 / Nq]
    let ov0p : List ℚ := [(Wlo : ℚ) / Nq, -1 / Nq]
    let ov1p : List ℚ := [-((N - Wlo : ℕ) : ℚ) / Nq, 1 / Nq]
    (piecePoly1 6 v6Step6 a0p a1p ov0p [0]).length ≤ 7 ∧
    (piecePoly1 6 v6Step6 a0p a1p [0] [0]).length ≤ 7 ∧
    (piecePoly1 6 v6Step6 a0p a1p [0] ov1p).length ≤ 7 := by
  decide +kernel

private theorem rat_pow_le_div_two_pow {q : ℚ} {e : ℕ}
    (hq0 : 0 ≤ q.num)
    (hnat : q.num.toNat ^ 394 * 2048 * 2 ^ e ≤ 2046 * q.den ^ 394) :
    q ^ 394 ≤ (2046 : ℚ) / (2048 * (2 : ℚ) ^ e) := by
  have hq : q = (q.num.toNat : ℚ) / (q.den : ℚ) := by
    have h1 : (q.num.toNat : ℤ) = q.num := Int.toNat_of_nonneg hq0
    conv_lhs => rw [← Rat.num_div_den q, ← h1]
    push_cast; rfl
  have hden : (0 : ℚ) < (q.den : ℚ) ^ 394 := by exact_mod_cast Nat.pow_pos q.pos
  rw [hq, div_pow, div_le_div_iff₀ hden (by positivity)]
  have hcast : ((q.num.toNat ^ 394 * 2048 * 2 ^ e : ℕ) : ℚ) ≤ ((2046 * q.den ^ 394 : ℕ) : ℚ) := by
    exact_mod_cast hnat
  push_cast at hcast
  simpa only [mul_assoc] using hcast

private theorem cost_from_tight {q : ℚ} {e : ℕ} (he : e ≤ 6900)
    (ht : q ^ 394 ≤ (2046 : ℚ) / (2048 * (2 : ℚ) ^ e)) :
    (1 : ℚ) / 2 ^ 6930 + (2048 / 2047 : ℚ) * (q ^ 394 + (1 : ℚ) / 2 ^ 8169) ≤
      (1 : ℚ) / 2 ^ e := by
  have h1 : (1 : ℚ) / 2 ^ 6930 ≤ (1 : ℚ) / (2 ^ 30 * (2 : ℚ) ^ e) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, one_mul, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have h2 : (1 : ℚ) / 2 ^ 8169 ≤ (1 : ℚ) / (2 ^ 30 * (2 : ℚ) ^ e) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, one_mul, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hpos : (0 : ℚ) < (2 : ℚ) ^ e := by positivity
  have h3 : (1 : ℚ) / (2 ^ 30 * (2 : ℚ) ^ e) + (2048 / 2047 : ℚ) *
      ((2046 : ℚ) / (2048 * (2 : ℚ) ^ e) + (1 : ℚ) / (2 ^ 30 * (2 : ℚ) ^ e)) ≤ (1 : ℚ) / 2 ^ e := by
    have hnum : (1 : ℚ) / 2 ^ 30 + (2048 / 2047 : ℚ) * ((2046 : ℚ) / 2048 + 1 / 2 ^ 30) ≤ 1 := by
      norm_num
    have heq : (1 : ℚ) / (2 ^ 30 * (2 : ℚ) ^ e) + (2048 / 2047 : ℚ) *
        ((2046 : ℚ) / (2048 * (2 : ℚ) ^ e) + (1 : ℚ) / (2 ^ 30 * (2 : ℚ) ^ e)) =
        ((1 : ℚ) / 2 ^ 30 + (2048 / 2047 : ℚ) * ((2046 : ℚ) / 2048 + 1 / 2 ^ 30)) / (2 : ℚ) ^ e := by
      ring
    rw [heq]
    exact div_le_div_of_nonneg_right hnum hpos.le
  exact (add_le_add h1 (mul_le_mul_of_nonneg_left (add_le_add ht h2) (by norm_num))).trans h3

private theorem tight_to_plain {q : ℚ} {e : ℕ}
    (h : q ^ 394 ≤ (2046 : ℚ) / (2048 * (2 : ℚ) ^ e)) :
    q ^ 394 ≤ (1 : ℚ) / 2 ^ e := by
  refine h.trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact mul_le_mul_of_nonneg_right (by norm_num : (2046 : ℚ) ≤ 2048) (by positivity)

private theorem cert_sym4_num_nonneg : 0 ≤ sym4WordBound.num := by decide +kernel

private theorem cert_sym4_nat :
    sym4WordBound.num.toNat ^ 394 * 2048 * 2 ^ 3311 ≤ 2046 * sym4WordBound.den ^ 394 := by
  decide +kernel

theorem cert_sym4 : sym4WordBound ^ 394 ≤ (1 : ℚ) / 2 ^ 3311 :=
  tight_to_plain (rat_pow_le_div_two_pow cert_sym4_num_nonneg cert_sym4_nat)

theorem cert_sym4_cost :
    (1 : ℚ) / 2 ^ 6930 + (2048 / 2047 : ℚ) * (sym4WordBound ^ 394 + (1 : ℚ) / 2 ^ 8169) ≤
      (1 : ℚ) / 2 ^ 3311 :=
  cost_from_tight (by decide) (rat_pow_le_div_two_pow cert_sym4_num_nonneg cert_sym4_nat)

private theorem cert_sym6_num_nonneg : 0 ≤ sym6WordBound.num := by decide +kernel

private theorem cert_sym6_nat :
    sym6WordBound.num.toNat ^ 394 * 2048 * 2 ^ 3504 ≤ 2046 * sym6WordBound.den ^ 394 := by
  decide +kernel

theorem cert_sym6 : sym6WordBound ^ 394 ≤ (1 : ℚ) / 2 ^ 3504 :=
  tight_to_plain (rat_pow_le_div_two_pow cert_sym6_num_nonneg cert_sym6_nat)

theorem cert_sym6_cost :
    (1 : ℚ) / 2 ^ 6930 + (2048 / 2047 : ℚ) * (sym6WordBound ^ 394 + (1 : ℚ) / 2 ^ 8169) ≤
      (1 : ℚ) / 2 ^ 3504 :=
  cost_from_tight (by decide) (rat_pow_le_div_two_pow cert_sym6_num_nonneg cert_sym6_nat)

/-! ## Section 3: Exact `12×12` NO-MIN Case 5 (`r = 2 + loop`) certificate (`≤ 1/2^3298`) -/

def B2Int (sr st sto : ℕ) : ℕ :=
  let c1 := st / 6; let c2 := (st / 3) % 2; let c3 := st % 3
  let ts := digTagNat sr
  (List.range 4).foldl (fun acc d =>
    let v3 := sr + 2 * d + c3
    let t3 := ts ^^^ digTagNat (v3 % 4)
    let c3o := v3 / 4
    (List.range 4).foldl (fun acc1 u1 =>
      let v1 := u1 + d + c1
      let t1 := digTagNat u1 ^^^ digTagNat (v1 % 4)
      let c1o := v1 / 4
      (List.range 4).foldl (fun acc2 u2 =>
        let v2 := u2 + d + c2
        let t2 := digTagNat u2 ^^^ digTagNat (v2 % 4)
        let c2o := v2 / 4
        if (t1 ^^^ t2 ^^^ t3) = 0 ∧ (c1o * 2 + c2o) * 3 + c3o = sto then
          acc2 + 1
        else acc2) acc1) acc) 0

def stepB2 (v : List ℕ) : List ℕ :=
  (List.range 12).map fun i =>
    (List.range 4).foldl (fun best sr =>
      let s := (List.range 12).foldl (fun acc j => acc + B2Int sr i j * v.getD j 0) 0
      max best ((s + 63) / 64)) 0

def v2Cert : List ℕ :=
  let v0 := List.replicate 12 1000000
  stepB2 (stepB2 (stepB2 (stepB2 (stepB2 (stepB2 (stepB2 v0))))))

def case5Bin (m b : ℕ) : ℚ :=
  let w : ℚ := 87 / 1024
  let eps : ℚ := 98 / 262144
  let we : ℚ := w + eps
  let K : ℕ := 64; let M : ℕ := 16
  let qlo : ℚ := (m : ℚ) / (M : ℚ); let qhi : ℚ := ((m + 1 : ℕ) : ℚ) / (M : ℚ)
  let plo : ℚ := (b : ℚ) / (K : ℚ); let phi : ℚ := ((b + 1 : ℕ) : ℚ) / (K : ℚ)
  let a0 : ℚ := 1 - plo + we
  let a1 : ℚ := phi + we
  let lo3 : ℚ := qlo + 2 * plo - 2 * eps
  let hi3 : ℚ := qhi + 2 * phi + 2 * eps
  let addC3 := fun (c1 c2 : ℕ) (wt : ℚ) =>
    (List.range 3).foldl (fun s (c3 : ℕ) =>
      if (c3 : ℚ) < hi3 ∧ lo3 < ((c3 + 1 : ℕ) : ℚ) then
        s + wt * ((v2Cert.getD ((c1 * 2 + c2) * 3 + c3) 0 : ℚ) / 1000000)
      else s) 0
  addC3 0 0 (a0 * a0) + addC3 0 1 (a0 * a1) + addC3 1 0 (a1 * a0) + addC3 1 1 (a1 * a1)

def case5WordBound : ℚ :=
  let eps : ℚ := 98 / 262144
  let K : ℕ := 64; let M : ℕ := 16
  (List.range M).foldl (fun best (m : ℕ) =>
    let tot : ℚ := (List.range K).foldl (fun acc (b : ℕ) => acc + case5Bin m b) 0
    max best (tot / (K : ℚ) + eps * (case5Bin m 0 + case5Bin m (K - 1)))) 0

private theorem cert_case5_num_nonneg : 0 ≤ case5WordBound.num := by decide +kernel

private theorem cert_case5_nat :
    case5WordBound.num.toNat ^ 394 * 2048 * 2 ^ 3298 ≤ 2046 * case5WordBound.den ^ 394 := by
  decide +kernel

theorem cert_case5 : case5WordBound ^ 394 ≤ (1 : ℚ) / 2 ^ 3298 :=
  tight_to_plain (rat_pow_le_div_two_pow cert_case5_num_nonneg cert_case5_nat)

theorem cert_case5_cost :
    (1 : ℚ) / 2 ^ 6930 + (2048 / 2047 : ℚ) * (case5WordBound ^ 394 + (1 : ℚ) / 2 ^ 8169) ≤
      (1 : ℚ) / 2 ^ 3298 :=
  cost_from_tight (by decide) (rat_pow_le_div_two_pow cert_case5_num_nonneg cert_case5_nat)

/-! ## Section 4: Exact `12×12` NO-MIN symmetric `r = 3 + loop` certificate (`≤ 1/2^4071`) -/

def B3Int (sr st sto : ℕ) : ℕ :=
  let k := st / 3; let c4 := st % 3
  let c1 := if 1 ≤ k then 1 else 0
  let c2 := if 2 ≤ k then 1 else 0
  let c3 := if 3 ≤ k then 1 else 0
  let ts := digTagNat sr
  (List.range 4).foldl (fun acc d =>
    let v4 := sr + 2 * d + c4
    let t4 := ts ^^^ digTagNat (v4 % 4)
    let c4o := v4 / 4
    (List.range 4).foldl (fun acc1 u1 =>
      let v1 := u1 + d + c1
      let t1 := digTagNat u1 ^^^ digTagNat (v1 % 4)
      let c1o := v1 / 4
      (List.range 4).foldl (fun acc2 u2 =>
        let v2 := u2 + d + c2
        let t2 := digTagNat u2 ^^^ digTagNat (v2 % 4)
        let c2o := v2 / 4
        (List.range 4).foldl (fun acc3 u3 =>
          let v3 := u3 + d + c3
          let t3 := digTagNat u3 ^^^ digTagNat (v3 % 4)
          let c3o := v3 / 4
          if (t1 ^^^ t2 ^^^ t3 ^^^ t4) = 0 ∧ (c1o + c2o + c3o) * 3 + c4o = sto then
            acc3 + 1
          else acc3) acc2) acc1) acc) 0

def stepB3 (v : List ℕ) : List ℕ :=
  (List.range 12).map fun i =>
    (List.range 4).foldl (fun best sr =>
      let s := (List.range 12).foldl (fun acc j => acc + B3Int sr i j * v.getD j 0) 0
      max best ((s + 255) / 256)) 0

def v3Cert : List ℕ :=
  let v0 := List.replicate 12 1000000
  stepB3 (stepB3 (stepB3 (stepB3 (stepB3 (stepB3 (stepB3 v0))))))

def r3LoopBin (m b : ℕ) : ℚ :=
  let w : ℚ := 87 / 1024
  let eps : ℚ := 98 / 262144
  let we : ℚ := w + eps
  let K : ℕ := 16; let M : ℕ := 8
  let qlo : ℚ := (m : ℚ) / (M : ℚ); let qhi : ℚ := ((m + 1 : ℕ) : ℚ) / (M : ℚ)
  let plo : ℚ := (b : ℚ) / (K : ℚ); let phi : ℚ := ((b + 1 : ℕ) : ℚ) / (K : ℚ)
  let a0 : ℚ := 1 - plo + we
  let a1 : ℚ := phi + we
  let lo4 : ℚ := qlo + 2 * plo - 2 * eps
  let hi4 : ℚ := qhi + 2 * phi + 2 * eps
  let addC4 := fun (k : ℕ) (wt : ℚ) =>
    (List.range 3).foldl (fun s (c4 : ℕ) =>
      if (c4 : ℚ) < hi4 ∧ lo4 < ((c4 + 1 : ℕ) : ℚ) then
        s + wt * ((v3Cert.getD (k * 3 + c4) 0 : ℚ) / 1000000)
      else s) 0
  addC4 0 (a0 ^ 3) + addC4 1 (3 * a0 ^ 2 * a1) + addC4 2 (3 * a0 * a1 ^ 2) + addC4 3 (a1 ^ 3)

def r3LoopWordBound : ℚ :=
  let eps : ℚ := 98 / 262144
  let K : ℕ := 16; let M : ℕ := 8
  (List.range M).foldl (fun best (m : ℕ) =>
    let tot : ℚ := (List.range K).foldl (fun acc (b : ℕ) => acc + r3LoopBin m b) 0
    max best (tot / (K : ℚ) + eps * (r3LoopBin m 0 + r3LoopBin m (K - 1)))) 0

private theorem cert_r3Loop_num_nonneg : 0 ≤ r3LoopWordBound.num := by decide +kernel

private theorem cert_r3Loop_nat :
    r3LoopWordBound.num.toNat ^ 394 * 2048 * 2 ^ 4071 ≤ 2046 * r3LoopWordBound.den ^ 394 := by
  decide +kernel

theorem cert_r3Loop : r3LoopWordBound ^ 394 ≤ (1 : ℚ) / 2 ^ 4071 :=
  tight_to_plain (rat_pow_le_div_two_pow cert_r3Loop_num_nonneg cert_r3Loop_nat)

theorem cert_r3Loop_cost :
    (1 : ℚ) / 2 ^ 6930 + (2048 / 2047 : ℚ) * (r3LoopWordBound ^ 394 + (1 : ℚ) / 2 ^ 8169) ≤
      (1 : ℚ) / 2 ^ 4071 :=
  cost_from_tight (by decide) (rat_pow_le_div_two_pow cert_r3Loop_num_nonneg cert_r3Loop_nat)

end Circuit.FringeWide
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
