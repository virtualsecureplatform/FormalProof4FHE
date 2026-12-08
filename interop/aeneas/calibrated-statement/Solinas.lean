namespace HasteBootsExtractedStatement
open Aeneas Aeneas.Std Result
open FormalProof4FHE.HasteBoots.NativeFields (goldilocksModulus)

private theorem solinas_prime : statement.native_field.P.val = 18446744069414584321 := by decide +kernel

/-- With canonical operands, both scalar butterfly outputs are the canonical
modular sum and difference. No machine addition or subtraction overflows. -/
theorem solinas_sum_difference (a b : Std.U64)
    (ha : a.val < goldilocksModulus) (hb : b.val < goldilocksModulus) :
    ∃ sum diff, statement.solinas_add a b = ok sum ∧ statement.solinas_sub a b = ok diff ∧
      sum.val = (a.val + b.val) % goldilocksModulus ∧
      diff.val = (a.val + goldilocksModulus - b.val) % goldilocksModulus := by
  unfold goldilocksModulus at *
  have prime := solinas_prime
  have limit : U64.max = 18446744073709551615 := by simp [U64.max, U64.numBits]
  obtain ⟨neg, negRun, negVal, _⟩ := WP.spec_imp_exists
    (UScalar.sub_spec (x := statement.native_field.P) (y := b) (by omega))
  have plus : ∃ s, statement.solinas_add a b = ok s ∧ s.val = (a.val + b.val) % 18446744069414584321 := by
    by_cases large : a ≥ neg
    · have cmp : neg.val ≤ a.val := large
      obtain ⟨s, run, val, _⟩ := WP.spec_imp_exists (UScalar.sub_spec cmp)
      exact ⟨s, by simpa only [statement.solinas_add, negRun, bind_tc_ok, ite_eq_left large] using run, by omega⟩
    · have cmp : ¬ neg.val ≤ a.val := large
      obtain ⟨s, run, val⟩ := WP.spec_imp_exists (U64.add_spec (x := a) (y := b) (by omega))
      exact ⟨s, by simpa only [statement.solinas_add, negRun, bind_tc_ok, ite_eq_right large] using run, by omega⟩
  obtain ⟨s, add, sumVal⟩ := plus
  by_cases large : a ≥ b
  · have cmp : b.val ≤ a.val := large
    obtain ⟨d, run, val, _⟩ := WP.spec_imp_exists (UScalar.sub_spec cmp)
    exact ⟨s,d,add,by simpa only [statement.solinas_sub, negRun, bind_tc_ok, ite_eq_left large] using run,sumVal,by omega⟩
  · have cmp : ¬ b.val ≤ a.val := large
    obtain ⟨d, run, val⟩ := WP.spec_imp_exists (U64.add_spec (x := a) (y := neg) (by omega))
    exact ⟨s,d,add,by simpa only [statement.solinas_sub, negRun, bind_tc_ok, ite_eq_right large] using run,sumVal,by omega⟩

/-- The final carry correction handles a wrapped sum as well as an
unwrapped sum above the modulus. The two summands may individually be
noncanonical; the reduction needs only their combined bound. -/
theorem solinas_finish_exact (low product : Std.U64)
    (bound : low.val + product.val < 2 * goldilocksModulus) :
    ∃ out, statement.solinas_finish low product = ok out ∧
      out.val = (low.val + product.val) % goldilocksModulus := by
  unfold goldilocksModulus at *
  let sum := core.num.U64.wrapping_add low product
  let sub := core.num.U64.wrapping_sub sum statement.native_field.P
  have size : UScalar.size .U64 = 18446744073709551616 := by simp [U64.size, U64.numBits]
  have sumVal : sum.val = (low.val + product.val) % 18446744073709551616 := by
    simp only [sum, core.num.U64.wrapping_add_val_eq, size]
  have subVal : sub.val = (sum.val + 4294967295) % 18446744073709551616 := by
    simp only [sub, core.num.U64.wrapping_sub_val_eq, size, solinas_prime]
  have lowBound := low.bv.isLt
  change low.val < 18446744073709551616 at lowBound
  have prodBound := product.bv.isLt
  change product.val < 18446744073709551616 at prodBound
  change ∃ out, (if sum < product then ok sub else if sum ≥ statement.native_field.P then ok sub else ok sum) =
    ok out ∧ _
  by_cases carry : sum < product
  · have cmp : sum.val < product.val := carry
    exact ⟨sub, ite_eq_left carry, by omega⟩
  · have cmp : ¬ sum.val < product.val := carry
    rw [ite_eq_right carry]
    by_cases reduce : sum ≥ statement.native_field.P
    · have ge : statement.native_field.P.val ≤ sum.val := reduce
      have prime := solinas_prime
      exact ⟨sub, ite_eq_left reduce, by omega⟩
    · have lt : ¬ statement.native_field.P.val ≤ sum.val := reduce
      have prime := solinas_prime
      exact ⟨sum, ite_eq_right reduce, by omega⟩

/-- Reducing the three limbs of the wide product gives the same residue
as reducing the entire product. The resulting sum meets the carry bound. -/
theorem limb_reduction (lo mid hi : ℕ) (loFits : lo < 2^64) (midFits : mid < 2^32) (hiFits : hi < 2^32) :
    let p := 18446744069414584321
    let low := if hi > lo then lo + p - hi else lo - hi
    let product := mid * 4294967295
    low + product < 2*p ∧
      (low + product) % p = (lo + mid*2^64 + hi*2^96) % p := by
  dsimp only
  split <;> rename_i cmp
  · have eqn : lo + mid*2^64 + hi*2^96 + 18446744069414584321 =
        (lo + 18446744069414584321 - hi + mid*4294967295) +
          18446744069414584321 * (mid + 4294967297*hi) := by omega
    constructor
    · omega
    · have eqMod := congrArg (· % 18446744069414584321) eqn
      simpa [Nat.add_mod_right] using eqMod.symm
  · have eqn : lo + mid*2^64 + hi*2^96 =
        (lo - hi + mid*4294967295) +
          18446744069414584321 * (mid + 4294967297*hi) := by omega
    constructor
    · omega
    · rw [eqn, Nat.add_mul_mod_self_left]

/-- The extracted carry block returns the canonical scalar product when
the preceding bit operations supply the three limbs of the u128 product. -/
theorem solinas_product_of_limbs (a b low product : Std.U64) (lo mid hi : ℕ)
    (loFits : lo < 2^64) (midFits : mid < 2^32) (hiFits : hi < 2^32)
    (wide : lo + mid*2^64 + hi*2^96 = a.val*b.val)
    (corrected : low.val = if hi > lo then lo + goldilocksModulus - hi else lo - hi)
    (shifted : product.val = mid * 4294967295) :
    ∃ out, statement.solinas_finish low product = ok out ∧ out.val = a.val*b.val % goldilocksModulus := by
  have ⟨bound, residue⟩ := limb_reduction lo mid hi loFits midFits hiFits
  obtain ⟨out, run, value⟩ := solinas_finish_exact low product (by rw [corrected, shifted]; exact bound)
  exact ⟨out, run, by rw [value, corrected, shifted, ← wide]; exact residue⟩

private theorem corrected_low_val (lo hi : Std.U64) (hiFits : hi.val < 2^32) :
    let raw := core.num.U64.wrapping_sub lo hi
    let low := if hi > lo then core.num.U64.wrapping_add raw statement.native_field.P else raw
    low.val = if hi.val > lo.val then lo.val + goldilocksModulus - hi.val else lo.val-hi.val := by
  intro raw low
  have loFits := lo.bv.isLt
  change lo.val < 2^64 at loFits
  have size : UScalar.size .U64 = 18446744073709551616 := by simp [U64.size,U64.numBits]
  have rawVal := core.num.U64.wrapping_sub_val_eq lo hi
  change raw.val = _ at rawVal
  rw [size] at rawVal
  unfold low goldilocksModulus
  by_cases borrow : hi > lo
  · have cmp : hi.val > lo.val := borrow
    simp only [ite_eq_left borrow, ite_eq_left cmp, core.num.U64.wrapping_add_val_eq, size, solinas_prime]
    omega
  · have cmp : ¬ hi.val > lo.val := borrow
    simp only [ite_eq_right borrow, ite_eq_right cmp]
    omega

/-- The entire Rust reduction suffix, starting at the three machine
limbs and including both wrapping corrections, returns the canonical residue. -/
theorem solinas_reduce_exact (lo mid hi : Std.U64) (midFits : mid.val < 2^32)
    (hiFits : hi.val < 2^32) :
    ∃ out, statement.solinas_reduce lo mid hi = ok out ∧
      out.val = (lo.val + mid.val*2^64 + hi.val*2^96) % goldilocksModulus := by
  let raw := core.num.U64.wrapping_sub lo hi
  let low := if hi > lo then core.num.U64.wrapping_add raw statement.native_field.P else raw
  have loFits := lo.bv.isLt
  change lo.val < 2^64 at loFits
  have lowVal := corrected_low_val lo hi hiFits
  change low.val = _ at lowVal
  obtain ⟨shift, shl, value, _⟩ := WP.spec_imp_exists
    (U64.ShiftLeft_IScalar_spec mid (32#i32) (by scalar_tac) (by scalar_tac))
  change shift.val = (mid.val <<< 32) % U64.size at value
  rw [Nat.shiftLeft_eq, show U64.size = 2^64 by simp [U64.size,U64.numBits]] at value
  have shifted : shift.val = mid.val * 4294967296 := by omega
  obtain ⟨product, sub, productVal, _⟩ := WP.spec_imp_exists
    (UScalar.sub_spec (x := shift) (y := mid) (by omega))
  have mul : product.val = mid.val * 4294967295 := by omega
  have ⟨bound, residue⟩ := limb_reduction lo.val mid.val hi.val loFits midFits hiFits
  obtain ⟨out, finish, result⟩ := solinas_finish_exact low product (by rw [lowVal,mul]; exact bound)
  refine ⟨out, ?_, by rw [result,lowVal,mul]; exact residue⟩
  by_cases borrow : hi > lo <;>
    simpa only [statement.solinas_reduce, statement.solinas_finish, low, raw, borrow,
      ite_true, ite_false, lift, bind_tc_ok, shl, sub] using finish

private def productLimbs (a b : Std.U64) : Result (Std.U64 × Std.U64 × Std.U64) := do
  let wide ← (UScalar.cast .U128 a) * (UScalar.cast .U128 b)
  let upper ← wide >>> (64#i32)
  let top := UScalar.cast .U64 upper
  let hi ← (top &&& 18446744069414584320#u64) >>> (32#i32)
  ok (UScalar.cast .U64 wide, top &&& 4294967295#u64, hi)

private theorem productLimbs_exact (a b : Std.U64) :
    ∃ lo mid hi, productLimbs a b = ok (lo,mid,hi) ∧ mid.val < 2^32 ∧ hi.val < 2^32 ∧
      lo.val + mid.val*2^64 + hi.val*2^96 = a.val*b.val := by
  have aFits := a.bv.isLt
  have bFits := b.bv.isLt
  change a.val < 2^64 at aFits
  change b.val < 2^64 at bFits
  have prodFits := Nat.mul_le_mul (Nat.le_pred_of_lt aFits) (Nat.le_pred_of_lt bFits)
  obtain ⟨wide, mult, wideVal⟩ := WP.spec_imp_exists (U128.mul_spec
    (x := UScalar.cast .U128 a) (y := UScalar.cast .U128 b) (by
      rw [U64.cast_U128_val_eq,U64.cast_U128_val_eq,U128.max_eq]; exact prodFits.trans (by decide +kernel)))
  rw [U64.cast_U128_val_eq,U64.cast_U128_val_eq] at wideVal
  obtain ⟨upper, shr, upperVal, _⟩ := WP.spec_imp_exists
    (U128.ShiftRight_IScalar_spec wide (64#i32) (by scalar_tac) (by scalar_tac))
  change upper.val = wide.val >>> 64 at upperVal
  rw [Nat.shiftRight_eq_div_pow] at upperVal
  let lo := UScalar.cast .U64 wide
  let top := UScalar.cast .U64 upper
  let mid := top &&& 4294967295#u64
  let mask := top &&& 18446744069414584320#u64
  have loVal : lo.val = wide.val % 2^64 := UScalar.cast_val_eq _ _
  have topVal : top.val = upper.val % 2^64 := UScalar.cast_val_eq _ _
  have midVal : mid.val = top.val % 2^32 := Nat.and_two_pow_sub_one_eq_mod _ 32
  obtain ⟨hi, shrHi, hiVal, _⟩ := WP.spec_imp_exists
    (U64.ShiftRight_IScalar_spec mask (32#i32) (by scalar_tac) (by scalar_tac))
  change hi.val = (top.val &&& 18446744069414584320) >>> 32 at hiVal
  rw [Nat.shiftRight_and_distrib] at hiVal
  change hi.val = (top.val >>> 32) &&& (2^32-1) at hiVal
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow] at hiVal
  have wideBound := wide.bv.isLt
  change wide.val < 2^128 at wideBound
  have topBound := top.bv.isLt
  change top.val < 2^64 at topBound
  refine ⟨lo,mid,hi,?_,by omega,by omega,by omega⟩
  simp only [productLimbs,mult,bind_tc_ok,shr,shrHi,top,mask,mid,lo]

/-- End-to-end execution of the scalar Rust multiplier, including widening,
the 128-bit multiply, both masks and both modular corrections. -/
theorem solinas_mul_exact (a b : Std.U64) :
    ∃ out, statement.solinas_mul () a b = ok out ∧ out.val = (a.val*b.val) % goldilocksModulus := by
  obtain ⟨lo,mid,hi,limbs,m,h,wide⟩ := productLimbs_exact a b
  obtain ⟨out,reduce,val⟩ := solinas_reduce_exact lo mid hi m h
  refine ⟨out,?_,by rw [val,wide]⟩
  have compose : statement.solinas_mul () a b = (do
      let (lo,mid,hi) ← productLimbs a b
      statement.solinas_reduce lo mid hi) := by
    simp only [statement.solinas_mul,productLimbs,statement.solinas_reduce,lift,bind_tc_ok,bind_assoc_eq]
  rw [compose,limbs,bind_tc_ok]
  exact reduce

/-- Both mutable operands after the pinned scalar forward butterfly. -/
theorem solinas_butterfly_exact (left right twiddle : Std.U64)
    (canonical : left.val < goldilocksModulus) :
    ∃ plus minus, statement.solinas_butterfly left right twiddle = ok (plus, minus) ∧
      let term := right.val * twiddle.val % goldilocksModulus
      plus.val = (left.val + term) % goldilocksModulus ∧
      minus.val = (left.val + goldilocksModulus - term) % goldilocksModulus := by
  obtain ⟨term, mul, value⟩ := solinas_mul_exact right twiddle
  have fits : term.val < goldilocksModulus := value ▸ Nat.mod_lt _ (by decide)
  obtain ⟨plus, minus, add, sub, sumVal, diffVal⟩ := solinas_sum_difference left term canonical fits
  exact ⟨plus, minus, by simp only [statement.solinas_butterfly, mul, add, sub, bind_tc_ok],
    value ▸ sumVal, value ▸ diffVal⟩


/-- The V3 expressions interpreted lane by lane select the canonical modular
sum and difference, including when an unselected candidate wraps. -/
theorem v3_lane_sum_difference (a b : Std.U64)
    (ha : a.val < goldilocksModulus) (hb : b.val < goldilocksModulus) :
    (∃ s, statement.v3_lane_add a b = ok s ∧ s.val = (a.val+b.val)%goldilocksModulus) ∧
    (∃ d, statement.v3_lane_sub a b = ok d ∧
      d.val = (a.val+goldilocksModulus-b.val)%goldilocksModulus) := by
  unfold goldilocksModulus at *
  let neg := core.num.U64.wrapping_sub statement.native_field.P b
  have width : UScalar.size .U64 = 18446744073709551616 := by simp [U64.size,U64.numBits]
  have nv : neg.val = 18446744069414584321-b.val := by
    simp only [neg,core.num.U64.wrapping_sub_val_eq,solinas_prime,width]
    omega
  simp only [statement.v3_lane_add,statement.v3_lane_sub,statement.lane4.splat_u64x4,
    statement.lane4.wrapping_sub_u64x4,statement.lane4.wrapping_add_u64x4,
    statement.lane4.cmp_gt_u64x4,statement.lane4.select_u64x4,bind_tc_ok,decide_eq_true_eq]
  change (∃ s, (if neg > a then _ else _) = ok s ∧ _) ∧
    (∃ d, (if b > a then _ else _) = ok d ∧ _)
  constructor
  · by_cases cmp : neg > a
    · rw [ite_eq_left cmp]
      refine ⟨_,rfl,?_⟩
      change a.val < neg.val at cmp
      simp only [core.num.U64.wrapping_add_val_eq,width]
      omega
    · rw [ite_eq_right cmp]
      refine ⟨_,rfl,?_⟩
      change ¬ a.val < neg.val at cmp
      rw [core.num.U64.wrapping_sub_val_eq, width, show (core.num.U64.wrapping_sub statement.native_field.P b).val = _ from nv]
      omega
  · by_cases cmp : b > a
    · rw [ite_eq_left cmp]
      refine ⟨_,rfl,?_⟩
      change a.val < b.val at cmp
      rw [core.num.U64.wrapping_add_val_eq, width, show (core.num.U64.wrapping_sub statement.native_field.P b).val = _ from nv]
      omega
    · rw [ite_eq_right cmp]
      refine ⟨_,rfl,?_⟩
      change ¬ a.val < b.val at cmp
      simp only [core.num.U64.wrapping_sub_val_eq,width]
      omega


/-- Both native SIMD carry masks select the scalar reduction in each lane. -/
theorem simd_lane_finish_exact (low product : Std.U64)
    (bound : low.val + product.val < 2 * goldilocksModulus) :
    ∃ out, statement.lane_finish4 low product = ok out ∧
      statement.lane_finish8 low product = ok out ∧
      out.val = (low.val + product.val) % goldilocksModulus := by
  obtain ⟨out,scalar,value⟩ := solinas_finish_exact low product bound
  refine ⟨out,?_,?_,value⟩ <;> rw [← scalar]
  all_goals
    let sum := core.num.U64.wrapping_add low product
    let p := statement.native_field.P
    change (if ((!decide (product > sum)) && decide (p > sum)) then ok sum
      else ok (core.num.U64.wrapping_sub sum p)) =
      (if sum < product then ok (core.num.U64.wrapping_sub sum p)
       else if sum ≥ p then ok (core.num.U64.wrapping_sub sum p) else ok sum)
    by_cases carry : sum < product
    · simp [carry]
    · by_cases below : sum < p
      · simp [carry,below,not_le_of_gt below]
      · simp [carry,below,le_of_not_gt below]


/-- Both SIMD reductions compute the residue of the full three-limb word. -/
theorem simd_lane_reduce_exact (lo mid hi : Std.U64) (midFits : mid.val < 2^32)
    (hiFits : hi.val < 2^32) :
    ∃ out, statement.lane_reduce4 lo mid hi = ok out ∧ statement.lane_reduce8 lo mid hi = ok out ∧
      out.val = (lo.val + mid.val*2^64 + hi.val*2^96) % goldilocksModulus := by
  let raw := core.num.U64.wrapping_sub lo hi
  let low := if hi > lo then core.num.U64.wrapping_add raw statement.native_field.P else raw
  have loFits := lo.bv.isLt
  change lo.val < 2^64 at loFits
  have lowVal := corrected_low_val lo hi hiFits
  change low.val = _ at lowVal
  obtain ⟨shift, shl, value, _⟩ := WP.spec_imp_exists
    (U64.ShiftLeft_IScalar_spec mid (32#i32) (by scalar_tac) (by scalar_tac))
  change shift.val = (mid.val <<< 32) % U64.size at value
  rw [Nat.shiftLeft_eq, show U64.size = 2^64 by simp [U64.size,U64.numBits]] at value
  have shifted : shift.val = mid.val * 4294967296 := by omega
  let product := core.num.U64.wrapping_sub shift mid
  have mul : product.val = mid.val * 4294967295 := by
    simp only [product,core.num.U64.wrapping_sub_val_eq,
      show UScalar.size .U64 = 18446744073709551616 by simp [U64.size,U64.numBits]]
    omega
  have ⟨bound,residue⟩ := limb_reduction lo.val mid.val hi.val loFits midFits hiFits
  obtain ⟨out,four,eight,result⟩ := simd_lane_finish_exact low product (by rw [lowVal,mul]; exact bound)
  refine ⟨out,?_,?_,by rw [result,lowVal,mul]; exact residue⟩
  · by_cases borrow : hi > lo <;>
      simpa [statement.lane_reduce4,statement.lane4.wrapping_sub_u64x4,statement.lane4.wrapping_add_u64x4,
        statement.lane4.cmp_gt_u64x4,statement.lane4.select_u64x4,borrow,low,raw,product,shl] using four
  · by_cases borrow : hi > lo <;>
      simpa [statement.lane_reduce8,statement.lane4.wrapping_sub_u64x4,statement.lane4.wrapping_add_u64x4,
        statement.lane4.cmp_gt_u64x4,statement.lane4.select_u64x4,borrow,low,raw,product,shl] using eight


/-- The pinned four- and eight-lane expressions, interpreted on a lane,
return the canonical residue for arbitrary 64-bit factors. -/
theorem simd_lane_mul_exact (a b : Std.U64) :
    ∃ out, statement.lane_mul4 a b = ok out ∧ statement.lane_mul8 a b = ok out ∧
      out.val = (a.val*b.val) % goldilocksModulus := by
  obtain ⟨lo,mid,hi,limbs,m,h,wide⟩ := productLimbs_exact a b
  obtain ⟨out,four,eight,val⟩ := simd_lane_reduce_exact lo mid hi m h
  refine ⟨out,?_,?_,by rw [val,wide]⟩
  · have compose : statement.lane_mul4 a b = (do
          let (lo,mid,hi) ← productLimbs a b
          statement.lane_reduce4 lo mid hi) := by
        simp only [statement.lane_mul4,productLimbs,statement.lane4.widening_mul_u64x4,
          statement.lane4.splat_u64x4,statement.lane4.and_u64x4,lift,bind_tc_ok,bind_assoc_eq]
    rw [compose,limbs,bind_tc_ok]
    exact four
  · have compose : statement.lane_mul8 a b = (do
          let (lo,mid,hi) ← productLimbs a b
          statement.lane_reduce8 lo mid hi) := by
        simp only [statement.lane_mul8,productLimbs,statement.lane4.widening_mul_u64x4,
          statement.lane4.splat_u64x4,statement.lane4.and_u64x4,lift,bind_tc_ok,bind_assoc_eq]
    rw [compose,limbs,bind_tc_ok]
    exact eight


private theorem v4_lane_ops (a b : Std.U64) :
    statement.v4_lane_add a b = statement.v3_lane_add a b ∧
    statement.v4_lane_sub a b = statement.v3_lane_sub a b := by
  simp only [statement.v4_lane_add,statement.v3_lane_add,statement.v4_lane_sub,statement.v3_lane_sub,
    statement.lane4.splat_u64x4,statement.lane4.wrapping_sub_u64x4,statement.lane4.wrapping_add_u64x4,
    statement.lane4.cmp_ge_u64x4,statement.lane4.cmp_gt_u64x4,statement.lane4.select_u64x4,
    bind_tc_ok,decide_eq_true_eq,← not_lt,ite_not,and_self]

/-- The same two canonical output words are produced by either SIMD forward
butterfly under lane semantics. Only the unweighted left input must be canonical. -/
theorem simd_lane_butterfly_exact (left right twiddle : Std.U64)
    (canonical : left.val < goldilocksModulus) :
    ∃ plus minus, statement.lane_butterfly4 left right twiddle = ok (plus,minus) ∧
      statement.lane_butterfly8 left right twiddle = ok (plus,minus) ∧
      let term := right.val * twiddle.val % goldilocksModulus
      plus.val = (left.val + term) % goldilocksModulus ∧
      minus.val = (left.val + goldilocksModulus - term) % goldilocksModulus := by
  obtain ⟨term,four,eight,value⟩ := simd_lane_mul_exact right twiddle
  have fits : term.val < goldilocksModulus := value ▸ Nat.mod_lt _ (by decide)
  obtain ⟨⟨plus,add,sumVal⟩,⟨minus,sub,diffVal⟩⟩ := v3_lane_sum_difference left term canonical fits
  obtain ⟨addEq,subEq⟩ := v4_lane_ops left term
  exact ⟨plus,minus,by simp only [statement.lane_butterfly4,four,bind_tc_ok,add,sub],
    by simp only [statement.lane_butterfly8,eight,bind_tc_ok,addEq,subEq,add,sub],
    value ▸ sumVal,value ▸ diffVal⟩

end HasteBootsExtractedStatement
