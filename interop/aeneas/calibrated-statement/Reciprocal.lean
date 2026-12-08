namespace HasteBootsExtractedStatement
open Aeneas Aeneas.Std Result
open statement.reciprocal

/-- Value represented by the four little-endian u64 limbs in concrete-ntt. -/
def wideValue (a : u256) : ℕ :=
  a.x0.val + 2^64*(a.x1.val + 2^64*(a.x2.val + 2^64*a.x3.val))

/-- Kernel evaluation of the extracted constructor at the calibrated prime. -/
theorem gold_divisor_new :
    Div64.new 18446744069414584321#u64 = ok
      ⟨⟨2#u64,18446744069414584319#u64,4294967295#u64,1#u64⟩,
        18446744078004518912#u128,18446744069414584321#u64⟩ := by
  rfl'

theorem mul_carry_exact (a b c : Std.U64) :
    ∃ lo hi, mul_with_carry a b c = ok (lo,hi) ∧ lo.val + 2^64*hi.val = a.val*b.val+c.val := by
  have aFits := a.bv.isLt
  have bFits := b.bv.isLt
  have cFits := c.bv.isLt
  change a.val < 2^64 at aFits
  change b.val < 2^64 at bFits
  change c.val < 2^64 at cFits
  have bound := Nat.mul_le_mul (Nat.le_pred_of_lt aFits) (Nat.le_pred_of_lt bFits)
  change a.val*b.val ≤ 340282366920938463426481119284349108225 at bound
  obtain ⟨prod,mult,prodVal⟩ := WP.spec_imp_exists (U128.mul_spec
    (x := UScalar.cast .U128 a) (y := UScalar.cast .U128 b) (by
      rw [U64.cast_U128_val_eq,U64.cast_U128_val_eq,U128.max_eq]; omega))
  rw [U64.cast_U128_val_eq,U64.cast_U128_val_eq] at prodVal
  obtain ⟨total,add,totalVal⟩ := WP.spec_imp_exists (U128.add_spec
    (x := prod) (y := UScalar.cast .U128 c) (by rw [U64.cast_U128_val_eq,U128.max_eq]; omega))
  rw [U64.cast_U128_val_eq] at totalVal
  obtain ⟨upper,shr,val,_⟩ := WP.spec_imp_exists
    (U128.ShiftRight_IScalar_spec total (64#i32) (by scalar_tac) (by scalar_tac))
  change upper.val = total.val >>> 64 at val
  rw [Nat.shiftRight_eq_div_pow] at val
  refine ⟨UScalar.cast .U64 total,UScalar.cast .U64 upper,by simp only [mul_with_carry,lift,bind_tc_ok,mult,add,shr],?_⟩
  simp only [UScalar.cast_val_eq,UScalarTy.U64_numBits_eq]
  omega

/-- The return carry of the four native limb steps is the high word of
the full product, including all carries between neighboring limbs. -/
theorem mul_wide_word_exact (a : u256) (b : Std.U64) :
    ∃ out high, a.mul_u256_u64 b = ok (out,high) ∧
      wideValue out + 2^256*high.val = wideValue a * b.val := by
  obtain ⟨l0,c0,r0,e0⟩ := mul_carry_exact a.x0 b 0#u64
  obtain ⟨l1,c1,r1,e1⟩ := mul_carry_exact a.x1 b c0
  obtain ⟨l2,c2,r2,e2⟩ := mul_carry_exact a.x2 b c1
  obtain ⟨l3,c3,r3,e3⟩ := mul_carry_exact a.x3 b c2
  refine ⟨⟨l0,l1,l2,l3⟩,c3,by simp only [u256.mul_u256_u64,r0,r1,r2,r3,bind_tc_ok],?_⟩
  change l0.val + 2^64*(l1.val + 2^64*(l2.val + 2^64*l3.val)) + 2^256*c3.val = _
  change l0.val + 2^64*c0.val = a.x0.val*b.val+0 at e0
  unfold wideValue
  simp only [Nat.add_mul,Nat.mul_assoc]
  omega

private theorem wide_bound (a : u256) : wideValue a < 2^256 := by
  have bound (word : Std.U64) : word.val < 2^64 := word.bv.isLt
  have h0 := bound a.x0
  have h1 := bound a.x1
  have h2 := bound a.x2
  have h3 := bound a.x3
  unfold wideValue
  omega

theorem reciprocal_high_word (a : u256) (b : Std.U64) :
    ∃ high, mul256_u64 a b = ok high ∧ high.val = wideValue a * b.val / 2^256 := by
  obtain ⟨out,high,run,total⟩ := mul_wide_word_exact a b
  have fits := wide_bound out
  exact ⟨high,by simp only [mul256_u64,run,bind_tc_ok],by omega⟩

private theorem adc_exact (a b : Std.U64) (c : Bool) :
    ∃ lo carry, adc a b c = ok (lo,carry) ∧
      lo.val + 2^64*carry.toNat = a.val + b.val + c.toNat := by
  let first := core.num.U64.overflowing_add a b
  let bit := UScalar.cast_fromBool .U64 c
  let last := core.num.U64.overflowing_add first.1 bit
  have h := core.num.U64.overflowing_add_eq a b
  have t := core.num.U64.overflowing_add_eq first.1 bit
  change (if _ then first.1.val + _ = _ ∧ first.2 = true else first.1.val = _ ∧ first.2 = false) at h
  change (if _ then last.1.val + _ = _ ∧ last.2 = true else last.1.val = _ ∧ last.2 = false) at t
  have lim : UScalar.max .U64 = 18446744073709551615 := by simp [U64.max_eq]
  have size : UScalar.size .U64 = 18446744073709551616 := by simp [U64.size,U64.numBits]
  rw [lim,size] at h t
  have bitVal : bit.val = c.toNat := by cases c <;> rfl
  have aFits : a.val < 2^64 := a.bv.isLt
  have bFits : b.val < 2^64 := b.bv.isLt
  refine ⟨last.1,first.2 || last.2, rfl, ?_⟩
  split at h <;> split at t <;> obtain ⟨hv,hb⟩ := h <;> obtain ⟨tv,tb⟩ := t <;>
    rw [hb,tb] <;> rw [bitVal] at tv <;> cases c <;>
    simp only [Bool.true_or, Bool.false_or, Bool.toNat_true, Bool.toNat_false] at * <;> omega

private theorem wide_add (a b : u256) :
    ∃ out, a.wrapping_add b = ok out ∧ wideValue out = (wideValue a + wideValue b) % 2^256 := by
  obtain ⟨l0,c0,r0,e0⟩ := adc_exact a.x0 b.x0 false
  obtain ⟨l1,c1,r1,e1⟩ := adc_exact a.x1 b.x1 c0
  obtain ⟨l2,c2,r2,e2⟩ := adc_exact a.x2 b.x2 c1
  obtain ⟨l3,c3,r3,e3⟩ := adc_exact a.x3 b.x3 c2
  let out : u256 := ⟨l0,l1,l2,l3⟩
  refine ⟨out,by simp only [u256.wrapping_add,u256.overflowing_add,r0,r1,r2,r3,bind_tc_ok,out],?_⟩
  have bound := wide_bound out
  change l0.val + 2^64*c0.toNat = a.x0.val+b.x0.val+0 at e0
  simp only [wideValue,out] at bound ⊢
  omega

private theorem wide_low_product (a : u256) (x : Std.U128) :
    ∃ out, a.wrapping_mul_u256_u128 x = ok out ∧ wideValue out = wideValue a*x.val % 2^256 := by
  let l := UScalar.cast .U64 x
  obtain ⟨upper,shr,upperVal,_⟩ := WP.spec_imp_exists
    (U128.ShiftRight_IScalar_spec x (64#i32) (by scalar_tac) (by scalar_tac))
  change upper.val = x.val >>> 64 at upperVal
  rw [Nat.shiftRight_eq_div_pow] at upperVal
  let h := UScalar.cast .U64 upper
  have xFits : x.val < 2^128 := x.bv.isLt
  have lVal : l.val = x.val % 2^64 := UScalar.cast_val_eq _ _
  have hVal : h.val = upper.val % 2^64 := UScalar.cast_val_eq _ _
  have splitX : x.val = l.val + 2^64*h.val := by omega
  obtain ⟨lhs,c0,m0,e0⟩ := mul_wide_word_exact a l
  obtain ⟨rhs,c1,m1,e1⟩ := mul_wide_word_exact a h
  let shift : u256 := ⟨0#u64,rhs.x0,rhs.x1,rhs.x2⟩
  obtain ⟨out,add,val⟩ := wide_add lhs shift
  refine ⟨out, by simpa only [u256.wrapping_mul_u256_u128,lift,bind_tc_ok,shr,l,h,m0,m1,shift] using add,?_⟩
  have shifted : 2^64*wideValue rhs = wideValue shift + 2^256*rhs.x3.val := by
    change 2^64*(_ + 2^64*(_+2^64*(_+2^64*_))) = 0 + 2^64*(_+2^64*(_+2^64*_)) + 2^256*_
    ring
  rw [val,splitX,Nat.mul_add,← Nat.mul_assoc, Nat.mul_comm (wideValue a) (2^64),Nat.mul_assoc,← e0,← e1,
    Nat.mul_add,shifted]
  omega

/-- Only the low 256-bit product remains to instantiate for rem_u128. -/
theorem gold_remainder_of_low_product (x : Std.U128) (d : Div64) (low : u256)
    (prime : d.divisor.val = 18446744069414584321)
    (run : d.double_reciprocal.wrapping_mul_u256_u128 x = ok low)
    (value : wideValue low = ((((2^256-1)/18446744069414584321+1)*x.val) % 2^256)) :
    ∃ out, Div64.rem_u128 x d = ok out ∧ out.val = x.val % 18446744069414584321 := by
  obtain ⟨out,high,exactVal⟩ := reciprocal_high_word low d.divisor
  refine ⟨out,by simpa only [Div64.rem_u128,run,bind_tc_ok] using high,?_⟩
  rw [exactVal,value,prime]
  exact FormalProof4FHE.HasteBoots.NativeGoldTwiddleIndex.reciprocal_remainder_exact x.val x.bv.isLt

/-- End-to-end correctness of the pinned reciprocal constructor and its
twiddle-generation remainder operation for every 128-bit input. -/
theorem gold_native_remainder (x : Std.U128) :
    ∃ out, (do let d ← Div64.new 18446744069414584321#u64
               Div64.rem_u128 x d) = ok out ∧ out.val = x.val % 18446744069414584321 := by
  rw [gold_divisor_new,bind_tc_ok]
  obtain ⟨low,run,value⟩ := wide_low_product
    ⟨2#u64,18446744069414584319#u64,4294967295#u64,1#u64⟩ x
  apply gold_remainder_of_low_product x
    ⟨⟨2#u64,18446744069414584319#u64,4294967295#u64,1#u64⟩,
      18446744078004518912#u128,18446744069414584321#u64⟩ low rfl run
  exact value

/-- The power advance in init_negacyclic_twiddles, with the actual divisor
constructor, performs exact modular multiplication for any two raw words. -/
theorem next_twiddle_exact (wk root : Std.U64) :
    ∃ out, (do let d ← Div64.new 18446744069414584321#u64
               statement.next_twiddle wk root d) = ok out ∧
      out.val = wk.val * root.val % 18446744069414584321 := by
  have aFits : wk.val < 2^64 := wk.bv.isLt
  have bFits : root.val < 2^64 := root.bv.isLt
  have bound := Nat.mul_le_mul (Nat.le_pred_of_lt aFits) (Nat.le_pred_of_lt bFits)
  obtain ⟨product,mult,val⟩ := WP.spec_imp_exists (U128.mul_spec
    (x := UScalar.cast .U128 wk) (y := UScalar.cast .U128 root) (by
      rw [U64.cast_U128_val_eq,U64.cast_U128_val_eq,U128.max_eq]; exact bound.trans (by decide +kernel)))
  rw [U64.cast_U128_val_eq,U64.cast_U128_val_eq] at val
  obtain ⟨out,run,residue⟩ := gold_native_remainder product
  refine ⟨out,?_,val ▸ residue⟩
  simpa only [gold_divisor_new,statement.next_twiddle,lift,bind_tc_ok,mult] using run

end HasteBootsExtractedStatement
