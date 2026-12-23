module

public import FormalProof4FHE.TFHE.PBSRoundoff

@[expose] public section

/-!
# A mathematical 53-bit rounding model and the biased conversion

Ties round to the even integer. Powers of two set the spacing of a
normal significand with 52 fractional bits. The exponent is unrestricted.
The final AVX2 conversion adds 3·2^51, so its rounded sum lies in the
closed interval [2^52,2^53] where all adjacent representable values
are one unit apart.
-/

namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Words.Fourier.Stockham

noncomputable section

def nearestEven (x : ℝ) : ℤ :=
  if x = (round x:ℝ) - 1/2 ∧ round x % 2 ≠ 0 then round x - 1 else round x

theorem nearest_error (x : ℝ) : |(nearestEven x:ℝ) - x| ≤ 1/2 := by
  unfold nearestEven
  split
  · rename_i h
    push_cast
    rw [abs_le]
    constructor <;> linarith [h.1]
  · rw [abs_sub_comm]
    exact abs_sub_round x

theorem nearest_even (x : ℝ) (h : |(nearestEven x:ℝ) - x| = 1/2) :
    nearestEven x % 2 = 0 := by
  have hr := (round_eq_iff (x := x) (n := round x)).mp rfl
  rw [Set.mem_Ico] at hr
  unfold nearestEven at h ⊢
  by_cases he : x = (round x:ℝ) - 1/2 ∧ round x % 2 ≠ 0
  · rw [ite_eq_left he]
    omega
  · rw [ite_eq_right he] at h ⊢
    by_contra hn
    have ht := abs_eq (by norm_num : (0:ℝ) ≤ 1/2) |>.mp h
    apply he
    exact ⟨by rcases ht with h|h <;> linarith, hn⟩

theorem bin_exists {x : ℝ} (hx : x ≠ 0) :
    ∃ e : ℤ, |x| ∈ Set.Ico ((2:ℝ)^e) (2^(e+1)) :=
  exists_mem_Ico_zpow (abs_pos.mpr hx) (by norm_num)

def binade (x : ℝ) : ℤ :=
  if h : x = 0 then 0 else (bin_exists h).choose

theorem binade_spec {x : ℝ} (hx : x ≠ 0) :
    2^binade x ≤ |x| ∧ |x| < 2^(binade x + 1) := by
  rw [binade, dite_eq_right hx]
  exact (bin_exists hx).choose_spec

theorem binade_eq {x : ℝ} {e : ℤ} (lo : 2^e ≤ |x|) (hi : |x| < 2^(e+1)) :
    binade x = e := by
  have hx := (show (0:ℝ) < 2^e by positivity).trans_le lo
  have hb := binade_spec (abs_pos.mp hx)
  have hm := zpow_right_strictMono₀ (by norm_num : (1:ℝ) < 2)
  have h₁ := hm.lt_iff_lt.mp (hb.1.trans_lt hi)
  have h₂ := hm.lt_iff_lt.mp (lo.trans_lt hb.2)
  omega

def spacing (x : ℝ) : ℝ := 2^binade x / 2^52

/-- Normal-significand rounding in a binade, with unbounded exponents. -/
def binary (x : ℝ) : ℝ :=
  if x = 0 then 0 else (nearestEven (x / spacing x) : ℝ) * spacing x

theorem binary_error (x : ℝ) : |binary x - x| ≤ u * |x| := by
  by_cases h : x = 0
  · simp [h, binary]
  rw [binary, ite_eq_right h]
  have hs : 0 < spacing x := by unfold spacing; positivity
  calc
    _ = |(nearestEven (x/spacing x):ℝ) - x/spacing x| * spacing x := by
      conv_rhs => rhs; rw [← abs_of_pos hs]
      rw [← abs_mul, sub_mul, div_mul_cancel₀ _ hs.ne']
    _ ≤ 1/2 * spacing x := mul_le_mul_of_nonneg_right (nearest_error _) hs.le
    _ = u * 2^binade x := by unfold spacing u; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (binade_spec h).1 u_pos.le

/-- Rounded exact roots give a particular table satisfying the scalar
contract. A concrete library may supply other certified coefficients. -/
def roundedRoots : Arithmetic where
  fl := binary
  rounded := binary_error
  coeff k := ⟨binary (turn k).re, binary (turn k).im⟩
  table k := by
    let f : Arithmetic := ⟨⟨binary,turn⟩,binary_error,fun _ => by
      rw [sub_self, norm_zero]; have := u_pos; positivity⟩
    refine (f.pair_error (turn k)).trans ?_
    rw [norm_turn, mul_one]
    linarith [u_pos]

def bias : ℤ := 6755399441055744

def biasedSum (x : ℝ) : ℤ := nearestEven (x + bias)

/-- High exponent word 0x433 plus the rounded significand field.
At the right endpoint the carry yields exactly 0x4340000000000000. -/
def biasedBits (x : ℝ) : ℤ := 0x4330000000000000 + (biasedSum x - 2^52)

def convert (x : ℝ) : ℤ := biasedBits x - 0x4338000000000000

theorem biased_range {x : ℝ} (h : |x| ≤ 2^51) : 2^52 ≤ biasedSum x ∧ biasedSum x ≤ 2^53 := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  have he := abs_le.mp (nearest_error (x + bias))
  change -(1/2) ≤ (biasedSum x:ℝ) - (x + bias) ∧ _ at he
  have h' : (2:ℤ)^52 - 1 < biasedSum x ∧ biasedSum x < (2:ℤ)^53 + 1 := by
    suffices ((2:ℤ)^52 - 1 : ℤ) < (biasedSum x:ℝ) ∧
        (biasedSum x:ℝ) < ((2:ℤ)^53 + 1 : ℤ) by exact_mod_cast this
    change -(1/2) ≤ (biasedSum x:ℝ) - (x + bias) ∧
      (biasedSum x:ℝ) - (x + bias) ≤ 1/2 at he
    norm_num [bias] at he ⊢
    constructor <;> linarith
  omega

theorem convert_eq (x : ℝ) : convert x = biasedSum x - bias := by
  unfold convert biasedBits bias
  ring

theorem binary_bias {x : ℝ} (h : |x| ≤ 2^51) :
    binary (x + bias) = (biasedSum x:ℝ) := by
  let t : ℝ := x + bias
  have bounds : 2^52 ≤ t ∧ t ≤ 2^53 := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp h
    norm_num [t,bias]
    constructor <;> linarith
  have ht : 0 < t := (by norm_num : (0:ℝ) < 2^52).trans_le bounds.1
  change binary t = (nearestEven t:ℝ)
  rw [binary, ite_eq_right ht.ne']
  rcases bounds.2.eq_or_lt with he|he
  · have hb : binade t = 53 := binade_eq (by rw [he]; norm_num) (by rw [he]; norm_num)
    rw [spacing, hb, he]
    norm_num [nearestEven, round_eq]
  · have hb : binade t = 52 := by
      apply binade_eq
      · rw [abs_of_pos ht]
        exact bounds.1
      · rw [abs_of_pos ht]
        norm_num at he ⊢
        exact he
    have hs : spacing t = 1 := by rw [spacing,hb]; norm_num
    rw [hs, div_one, mul_one]

/-- Decode the unsigned exponent and fraction fields of a positive
normal binary64 word. -/
def positiveNormal (b : ℤ) : ℝ :=
  (1 + ((b % 2^52 : ℤ):ℝ)/2^52) * 2^(b / 2^52 - 1023)

theorem biased_bits_value {x : ℝ} (h : |x| ≤ 2^51) :
    positiveNormal (biasedBits x) = binary (x + bias) := by
  rw [binary_bias h]
  have hr := biased_range h
  unfold biasedBits positiveNormal
  rcases hr.2.eq_or_lt with he|he
  · rw [he]
    norm_num
  · have hf : (0x4330000000000000 + (biasedSum x - 2^52)) % 2^52 = biasedSum x - 2^52 := by omega
    have he : (0x4330000000000000 + (biasedSum x - 2^52)) / 2^52 - 1023 = 52 := by omega
    rw [hf, he]
    norm_num
    ring

theorem convert_error (x : ℝ) (conv : Conversion) : |(convert x:ℝ) - x| ≤ conv.radius := by
  rw [convert_eq, Int.cast_sub, show (biasedSum x:ℝ) - bias - x =
    (biasedSum x:ℝ) - (x+bias) by ring]
  exact (nearest_error (x+bias)).trans (by cases conv <;> norm_num [Conversion.radius])

end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Words.Fourier.Stockham
