module

public import FormalProof4FHE.TFHE.PBSBinary
public import FormalProof4FHE.TFHE.PBSRootCheck

@[expose] public section

/-!
# Exact grids and finite exponents

A sum preserves a common dyadic grid. A product adds the two grid
exponents. Normal rounding preserves every grid. If the exact argument
is already on the grid 2^(-1074), the subnormal branch of round-to-nearest
is exact whenever it is used. We carry both a grid and a coarse upper
bound for each lane in order to rule out overflow as well.
-/

namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Words.Fourier.Stockham

noncomputable section

def Grid (d : ℕ) (x : ℝ) : Prop := ∃ n : ℤ, x * 2^d = n

variable {d e s t : ℕ} {x y : ℝ}

theorem Grid.weaken (h : Grid d x) (hd : d ≤ e) : Grid e x := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hd
  obtain ⟨n,hn⟩ := h
  exact ⟨n * 2^k, by rw [pow_add, ← mul_assoc, hn]; push_cast; rfl⟩

theorem Grid.neg (h : Grid d x) : Grid d (-x) := by
  obtain ⟨n,hn⟩ := h
  exact ⟨-n, by rw [neg_mul, hn, Int.cast_neg]⟩

theorem Grid.add (hx : Grid d x) (hy : Grid d y) : Grid d (x+y) := by
  obtain ⟨n,hn⟩ := hx
  obtain ⟨m,hm⟩ := hy
  exact ⟨n+m, by rw [add_mul, hn, hm, Int.cast_add]⟩

theorem Grid.mul (hx : Grid d x) (hy : Grid e y) : Grid (d+e) (x*y) := by
  obtain ⟨n,hn⟩ := hx
  obtain ⟨m,hm⟩ := hy
  exact ⟨n*m, by rw [pow_add, mul_mul_mul_comm, hn, hm, Int.cast_mul]⟩

theorem nearest_integer (n : ℤ) : nearestEven (n:ℝ) = n := by
  rw [nearestEven, round_intCast]
  exact ite_eq_right (fun h => by linarith [h.1])

theorem Grid.zpow {k : ℤ} (hk : 0 ≤ k) : ∃ n : ℤ, (2:ℝ)^k = n := by
  refine ⟨2^k.toNat, ?_⟩
  rw [Int.cast_pow, Int.cast_ofNat, ← zpow_natCast, Int.toNat_of_nonneg hk]

theorem spacing_shift (x : ℝ) (d : ℕ) :
    spacing x * 2^d = 2^(binade x - 52 + (d:ℤ)) := by
  rw [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0),
    zpow_natCast]
  norm_num [spacing]

theorem Grid.exact (h : Grid d x) (hs : binade x - 52 + (d:ℤ) ≤ 0) :
    binary x = x := by
  by_cases hx : x = 0
  · simp [hx,binary]
  rw [binary, ite_eq_right hx]
  obtain ⟨n,hn⟩ := h
  obtain ⟨m,hm⟩ := Grid.zpow (neg_nonneg.mpr hs)
  have hp : 0 < spacing x := by unfold spacing; positivity
  have he : x / spacing x = ((n*m:ℤ):ℝ) := by
    rw [Int.cast_mul, ← hn, ← hm, zpow_neg, ← spacing_shift]
    field_simp
  rw [he, nearest_integer, ← he, div_mul_cancel₀ _ hp.ne']

theorem Grid.rounded (h : Grid d x) : Grid d (binary x) := by
  rcases le_total (binade x - 52 + (d:ℤ)) 0 with he|he
  · rwa [h.exact he]
  by_cases hx : x = 0
  · simpa [hx, binary] using h
  obtain ⟨n,hn⟩ := Grid.zpow he
  refine ⟨nearestEven (x/spacing x) * n, ?_⟩
  rw [binary, ite_eq_right hx, mul_assoc, spacing_shift, hn, Int.cast_mul]

/-- The unused overflow branch is a sentinel. In the gradual-underflow
region, round to the nearest multiple of 2^(-1074). -/
def finiteRound (x : ℝ) : ℝ :=
  if 2^1024 ≤ |binary x| then 0
  else if |x| < 1/2^1022 then (nearestEven (x * 2^1074) : ℝ) / 2^1074 else binary x

theorem binary_size (x : ℝ) : |binary x| ≤ 2 * |x| := by
  calc
    _ ≤ |binary x - x| + |x| := by
      simpa only [Real.norm_eq_abs] using norm_le_norm_sub_add (binary x) x
    _ ≤ u * |x| + |x| := add_le_add (binary_error x) le_rfl
    _ ≤ _ := by nlinarith [show u ≤ 1 by norm_num [u],abs_nonneg x]

theorem Grid.subnormal (h : Grid d x) (hd : d ≤ 1074) (hx : |x| < 1/2^1022) :
    binary x = x ∧ (nearestEven (x * 2^1074) : ℝ) / 2^1074 = x := by
  have hg := h.weaken hd
  constructor
  · by_cases hz : x = 0
    · simp [hz,binary]
    have ht : (2:ℝ)^binade x < 2^(-1022 : ℤ) := by
      rw [zpow_neg, inv_eq_one_div]
      exact (binade_spec hz).1.trans_lt hx
    have he := (zpow_right_strictMono₀ (by norm_num : (1:ℝ) < 2)).lt_iff_lt.mp ht
    exact hg.exact (by omega)
  · obtain ⟨n,hn⟩ := hg
    rw [hn, nearest_integer, ← hn, mul_div_cancel_right₀ _ (by positivity : (2:ℝ)^1074 ≠ 0)]

structure Lane (d s : ℕ) (x : ℝ) : Prop where
  grid : Grid d x
  size : |x| ≤ 2^s

theorem Lane.weaken (h : Lane d s x) (hd : d ≤ e) (hs : s ≤ t) : Lane e t x :=
  ⟨h.grid.weaken hd, h.size.trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hs)⟩

theorem Lane.rounded (h : Lane d s x) : Lane d (s+1) (binary x) where
  grid := h.grid.rounded
  size := by
    rw [pow_succ']
    exact (binary_size x).trans (mul_le_mul_of_nonneg_left h.size (by norm_num))

theorem Lane.agree (h : Lane d s x) (hd : d ≤ 1074) (hs : s ≤ 1022) :
    finiteRound x = binary x := by
  have ho : |binary x| < 2^1024 := h.rounded.size.trans_lt
    (pow_lt_pow_right₀ (by norm_num : (1:ℝ) < 2) (by omega))
  rw [finiteRound, ite_eq_right (not_le.mpr ho)]
  split
  · rename_i hx
    obtain ⟨h₁,h₂⟩ := h.grid.subnormal hd hx
    exact h₂.trans h₁.symm
  · rfl

theorem Lane.neg (h : Lane d s x) : Lane d s (-x) :=
  ⟨h.grid.neg, by rw [abs_neg]; exact h.size⟩

theorem Lane.add (hx : Lane d s x) (hy : Lane d s y) : Lane d (s+1) (x+y) :=
  ⟨hx.grid.add hy.grid, (abs_add_le x y).trans
    ((add_le_add hx.size hy.size).trans_eq (by rw [pow_succ', two_mul]))⟩

theorem Lane.mul (hx : Lane d s x) (hy : Lane e t y) : Lane (d+e) (s+t) (x*y) where
  grid := hx.grid.mul hy.grid
  size := by rw [abs_mul, pow_add]; exact mul_le_mul hx.size hy.size (abs_nonneg _) (by positivity)

theorem Lane.scaled (h : Lane d s x) : Lane (d+9) s (x/512) where
  grid := by
    obtain ⟨n,hn⟩ := h.grid
    refine ⟨n, ?_⟩
    rw [pow_add, ← hn]
    ring
  size := by
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 512)]
    exact (div_le_self (abs_nonneg x) (by norm_num)).trans h.size

structure Twiddles where
  value : ℤ → ℂ
  accuracy : ∀ k, ‖value k - turn k‖ ≤ 4*u
  real_grid : ∀ k, Grid (trigBits k) (value k).re
  imag_grid : ∀ k, Grid (trigBits k) (value k).im

def Twiddles.ideal (w : Twiddles) : Arithmetic :=
  ⟨⟨binary,w.value⟩,binary_error,w.accuracy⟩

def Twiddles.machine (w : Twiddles) : Engine := ⟨finiteRound,w.value⟩

/-- Equality of the finite and ideal executions together with a common
grid and range for the two lanes. -/
structure Lanes (d s : ℕ) (a b : ℂ) : Prop where
  eq : a = b
  re : Lane d s b.re
  im : Lane d s b.im

variable {a b c z : ℂ}

theorem Twiddles.lanes (w : Twiddles) (k : ℤ) :
    Lanes (trigBits k) 1 (w.machine.coeff k) (w.ideal.coeff k) := by
  have h : ‖w.value k‖ ≤ 2^1 := by
    refine (norm_le_norm_sub_add _ (turn k)).trans ((add_le_add (w.accuracy k) le_rfl).trans ?_)
    norm_num [norm_turn,u]
  exact ⟨rfl, ⟨w.real_grid k, (Complex.abs_re_le_norm _).trans h⟩,
    ⟨w.imag_grid k, (Complex.abs_im_le_norm _).trans h⟩⟩

namespace Lanes

theorem weaken (h : Lanes d s a b) (hd : d ≤ e) (hs : s ≤ t) : Lanes e t a b :=
  ⟨h.eq,h.re.weaken hd hs,h.im.weaken hd hs⟩

theorem zero (d s : ℕ) : Lanes d s 0 0 := by
  have h : Lane d s 0 := ⟨⟨0,by simp⟩,by simp⟩
  exact ⟨rfl,h,h⟩

theorem add (h : Lanes d s a b) (k : Lanes d s c z) : Lanes d (s+1) (a+c) (b+z) :=
  ⟨by rw [h.eq,k.eq],h.re.add k.re,h.im.add k.im⟩

theorem neg (h : Lanes d s a b) : Lanes d s (-a) (-b) :=
  ⟨by rw [h.eq], h.re.neg, h.im.neg⟩

theorem I_mul (h : Lanes d s a b) : Lanes d s (Complex.I*a) (Complex.I*b) := by
  rw [Complex.I_mul,Complex.I_mul]
  exact ⟨by rw [h.eq], h.im.neg, h.re⟩

theorem ofReal_mul (hx : Lane e t x) (h : Lanes d s a b) :
    Lanes (e+d) (t+s) (x*a) (x*b) := by
  refine ⟨by rw [h.eq], ?_, ?_⟩
  · simpa using hx.mul h.re
  · simpa using hx.mul h.im

theorem scaled (h : Lanes d s a b) : Lanes (d+9) s (a/512) (b/512) := by
  refine ⟨by rw [h.eq], ?_, ?_⟩
  · simpa using h.re.scaled
  · simpa using h.im.scaled

theorem pair (h : Lanes d s a b) (w : Twiddles) (hd : d ≤ 1074) (hs : s ≤ 1022) :
    Lanes d (s+1) (w.machine.pair a) (w.ideal.pair b) := by
  rw [h.eq]
  exact ⟨Complex.ext (h.re.agree hd hs) (h.im.agree hd hs),h.re.rounded,h.im.rounded⟩

theorem cmul (h : Lanes d s a b) (k : Lanes e t c z) (w : Twiddles)
    (hd : d+e ≤ 1074) (hs : s+t+2 ≤ 1022) :
    Lanes (d+e) (s+t+3) (w.machine.cmul a c) (w.ideal.cmul b z) := by
  rw [h.eq]
  have hi := (ofReal_mul h.im k).pair w hd (by omega)
  have hr := (ofReal_mul h.re k).weaken le_rfl (Nat.le_succ _)
  exact (hr.add hi.I_mul).pair w hd hs

end Lanes

end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Words.Fourier.Stockham
