module
public import FormalProof4FHE.HasteBoots.NTTButterfly
@[expose] public section

namespace FormalProof4FHE.HasteBoots.NativeGoldTwiddleIndex

/-- Encode the recursion path in the order in which its bits appear in an
output address. Appending a tail of width n makes the head the high bit. -/
def pathBits : (n : ℕ) → MatrixFold.Cube n → BitVec n
  | 0, _ => 0
  | n+1, (bit,tail) => (BitVec.ofBool bit ++ pathBits n tail).cast (Nat.add_comm 1 n)

private theorem append_value {m n : ℕ} (a : BitVec m) (b : BitVec n) :
    (a ++ b).toNat = a.toNat * 2^n + b.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt b.isLt, Nat.shiftLeft_eq]

private theorem address (n : ℕ) (cell : MatrixFold.Cube n) :
    (pathBits n cell).toNat = (NTTButterfly.outputIndex n cell).val := by
  induction n with
  | zero => cases cell; rfl
  | succ n ih =>
    rcases cell with ⟨b,t⟩
    rw [NTTButterfly.outputIndex_succ_val]
    rw [pathBits,BitVec.toNat_cast,append_value,ih]
    cases b <;> simp

private theorem exponent (n : ℕ) (cell : MatrixFold.Cube n) :
    (pathBits n cell).reverse.toNat = (FlatMatrixFold.index n cell).val := by
  induction n with
  | zero => cases cell; rfl
  | succ n ih =>
    rcases cell with ⟨b,t⟩
    rw [FlatMatrixFold.index_succ_val]
    rw [pathBits,BitVec.reverse_cast,BitVec.toNat_cast,BitVec.reverse_append,BitVec.toNat_cast,append_value,ih]
    cases b <;> simp [Nat.mul_comm,BitVec.reverse]

/-- Reversing the low n bits gives the exponent index used by the model. -/
theorem reverse_index (n : ℕ) (i : Fin (2^n)) :
    (BitVec.ofNat n i.val).reverse.toNat = (NTTButterfly.reverseIndex n i).val := by
  let cell := (NTTButterfly.outputIndex n).symm i
  have eqv : NTTButterfly.outputIndex n cell = i := Equiv.apply_symm_apply _ _
  have bits : BitVec.ofNat n i.val = pathBits n cell := by
    rw [← eqv, ← address, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [bits,exponent,← eqv,NTTButterfly.reverseIndex_outputIndex]

/-- The Rust bit_rev expression first reverses the full word and then
shifts away the unused bits. The caller supplies the shift-width bound. -/
theorem word_reverse_index (n pad : ℕ) (i : Fin (2^n)) :
    (((BitVec.ofNat (pad+n) i.val).reverse >>> pad).toNat) =
      (NTTButterfly.reverseIndex n i).val := by
  have padded : BitVec.ofNat (pad+n) i.val = (0#pad ++ BitVec.ofNat n i.val) := by
    apply BitVec.eq_of_toNat_eq
    rw [append_value]
    have fits := i.isLt
    have big : i.val < 2^(pad+n) := fits.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    simp [Nat.mod_eq_of_lt big]
  have zeroRev : (0#pad).reverse = 0#pad := BitVec.reverse_eq_zero_iff.mpr rfl
  rw [padded,BitVec.toNat_ushiftRight,BitVec.reverse_append,BitVec.toNat_cast,append_value,
    zeroRev,Nat.shiftRight_eq_div_pow,reverse_index]
  simp

/-- Forward-table writes and the running power of the root. The limb
width pad+n and the right shift match the native bit_rev expression. -/
def fill {F : Type} [Monoid F] (root : F) (n pad : ℕ) (initial : ℕ → F) :
    ℕ → (ℕ → F) × F
  | 0 => (initial, 1)
  | k+1 =>
    let (table, power) := fill root n pad initial k
    let slot := ((BitVec.ofNat (pad+n) k).reverse >>> pad).toNat
    (Function.update table slot power, power * root)

private theorem fill_prefix {F : Type} [Monoid F] (root : F) (n pad : ℕ)
    (initial : ℕ → F) (k : ℕ) (fits : k ≤ 2^n) :
    (fill root n pad initial k).2 = root^k ∧
    ∀ i : Fin (2^n), i.val < k →
      (fill root n pad initial k).1 (NTTButterfly.reverseIndex n i).val = root^i.val := by
  induction k with
  | zero => exact ⟨(pow_zero _).symm, fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ k ih =>
    obtain ⟨power, previous⟩ := ih (by omega)
    let idx : Fin (2^n) := ⟨k, by omega⟩
    have slot : ((BitVec.ofNat (pad+n) k).reverse >>> pad).toNat =
        (NTTButterfly.reverseIndex n idx).val := word_reverse_index n pad idx
    constructor
    · simp only [fill, power,pow_succ]
    · intro i bound
      simp only [fill, slot]
      by_cases same : i = idx
      · subst i
        simpa only [Function.update_self] using power
      · have distinct : (NTTButterfly.reverseIndex n i).val ≠ (NTTButterfly.reverseIndex n idx).val :=
          fun eqn => same ((NTTButterfly.reverseIndex n).injective (Fin.ext eqn))
        have different : i.val ≠ k := fun eqn => same (Fin.ext eqn)
        rw [Function.update_of_ne distinct]
        exact previous i (by omega)

/-- After all forward-table writes, every exponent has its power at its
bit-reversed address, independently of the original table contents. -/
theorem forward_table {F : Type} [Monoid F] (root : F) (n pad : ℕ)
    (initial : ℕ → F) (i : Fin (2^n)) :
    (fill root n pad initial (2^n)).1 (NTTButterfly.reverseIndex n i).val = root^i.val :=
  (fill_prefix root n pad initial _ (Nat.le_refl _)).2 i i.isLt

/-- At recursion depth `depth`, node `j` starts its local stage `stage`
at table offset `(2^depth + j) * 2^stage`. For any nonterminal stage
the remaining table covers all complete coefficient groups, so the
scalar kernel's zip with the twiddle suffix processes every group. -/
theorem scalar_stage_group_count (depth stage remaining : ℕ) (j : Fin (2^depth)) :
    let stride := 2^(remaining+1)
    let rowLength := 2^stage * stride
    let tableLength := 2^depth * rowLength
    let start := (2^depth + j.val) * 2^stage
    min (tableLength - start) (rowLength / stride) = 2^stage := by
  dsimp only
  have groupCount : 2^stage * 2^(remaining+1) / 2^(remaining+1) = 2^stage :=
    Nat.mul_div_cancel _ (by positivity)
  rw [groupCount, min_eq_right]
  have lastNode : 2^depth + j.val + 1 ≤ 2^depth * 2 := by
    have := j.isLt
    omega
  have capacity : (2^depth + j.val) * 2^stage + 2^stage ≤
      2^depth * (2^stage * 2^(remaining+1)) := calc
    _ = (2^depth + j.val + 1) * 2^stage := by ring
    _ ≤ (2^depth * 2) * 2^stage := Nat.mul_le_mul_right _ lastNode
    _ = (2^depth * 2^stage) * 2 := by ring
    _ ≤ (2^depth * 2^stage) * 2^(remaining+1) := by
      apply Nat.mul_le_mul_left
      rw [pow_succ]
      have : 0 < 2^remaining := by positivity
      omega
    _ = _ := Nat.mul_assoc _ _ _
  omega

/-- Each regular AVX2 stage doubles the group count and the table offset
before testing whether another stage precedes the packed tail. -/
def packedOffset (limit : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, start => start
  | fuel+1, groups, start =>
    if groups*2 < limit then packedOffset limit fuel (groups*2) (start*2)
    else start*2

theorem packedOffset_exact (levels groups start : ℕ) (positive : 0 < groups) :
    packedOffset (groups*2^(levels+1)) (levels+1) groups start =
      start*2^(levels+1) := by
  induction levels generalizing groups start with
  | zero => simp [packedOffset]
  | succ levels ih =>
    have scale : groups*2^(levels+1+1) = (groups*2)*2^(levels+1) := by
      rw [pow_succ (2:ℕ) (levels+1)]
      ring
    have more : groups*2 < groups*2^(levels+1+1) := by
      rw [scale]
      have power : 0 < 2^levels := by positivity
      have two : 1 < 2^(levels+1) := by rw [pow_succ]; omega
      exact lt_mul_of_one_lt_right (by positivity) two
    rw [packedOffset, ite_eq_left more, scale, ih _ _ (by positivity), pow_succ (2:ℕ) (levels+1)]
    ring

/-- The final two AVX2 stages each process eight coefficients per
iteration. Their twiddle suffixes are chunked by two and four words
respectively, with the second stage starting at twice the first offset. -/
theorem packed_stage_group_counts (depth blocks : ℕ) (j : Fin (2^depth)) :
    let row := blocks * 8
    let table := 2^depth * row
    let start := (2^depth + j.val) * (blocks * 2)
    min ((table - start) / 2) (row / 8) = blocks ∧
      min ((table - start * 2) / 4) (row / 8) = blocks := by
  dsimp only
  rw [Nat.mul_div_cancel _ (by decide : 0 < 8)]
  have lastNode : 2^depth + j.val + 1 ≤ 2^depth * 2 := by
    have := j.isLt
    omega
  have bound := Nat.mul_le_mul_right blocks lastNode
  have cap : (2^depth+j.val)*blocks + blocks ≤ (2^depth*blocks)*2 := by
    convert bound using 1 <;> ring
  have tableSize : 2^depth*(blocks*8) = (2^depth*blocks)*8 := by ring
  have offset : (2^depth+j.val)*(blocks*2) = ((2^depth+j.val)*blocks)*2 := by ring
  rw [tableSize, offset]
  constructor <;> apply min_eq_right <;> omega

/-- Integer semantics of the pinned Div64::rem_u128 path. The first
product keeps its low 256 bits; the second returns its high word. -/
def reciprocalRemainder (x : ℕ) : ℕ :=
  let p := 18446744069414584321
  let width := 2^256
  let reciprocal := (width-1)/p + 1
  ((reciprocal*x % width)*p)/width

/-- The low-product/high-product formula used while filling the twiddle
table is exact over the full u128 input domain. -/
theorem reciprocal_remainder_exact (x : ℕ) (fits : x < 2^128) :
    reciprocalRemainder x = x % 18446744069414584321 := by
  let p : ℕ := 18446744069414584321
  let width : ℕ := 2^256
  let c := (width-1)/p+1
  let e := c*p-width
  have scale : c*p = width+e := by decide +kernel
  let q := x/p
  let r := x%p
  have decomp : x = q*p+r := (Nat.div_add_mod' x p).symm
  have remLt : r < p := Nat.mod_lt _ (by decide)
  have excess : x*e < width := by
    exact (Nat.mul_lt_mul_of_pos_right fits (by decide : 0 < e)).trans_le (by decide +kernel)
  let low := q*e+c*r
  have full : c*x = q*width+low := by
    rw [decomp]
    dsimp only [low]
    calc
      c*(q*p+r) = q*(c*p)+c*r := by ring
      _ = _ := by rw [scale]; ring
  have scaled : low*p = r*width+x*e := by
    dsimp only [low]
    rw [decomp]
    calc
      (q*e+c*r)*p = q*p*e+r*(c*p) := by ring
      _ = _ := by rw [scale]; ring
  have lowLt : low < width := by
    have small : low*p < p*width := calc
      low*p = r*width+x*e := scaled
      _ < r*width+width := Nat.add_lt_add_left excess _
      _ = (r+1)*width := (Nat.succ_mul _ _).symm
      _ ≤ p*width := Nat.mul_le_mul_right _ remLt
    rw [Nat.mul_comm p width] at small
    exact Nat.lt_of_mul_lt_mul_right small
  have kept : c*x % width = low := by
    rw [full,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt lowLt]
  change (c*x % width*p)/width = r
  rw [kept,scaled,Nat.mul_comm r width,Nat.mul_add_div (by decide : 0 < width),Nat.div_eq_of_lt excess,Nat.add_zero]

end FormalProof4FHE.HasteBoots.NativeGoldTwiddleIndex
