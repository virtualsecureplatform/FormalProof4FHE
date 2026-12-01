namespace HasteBootsExtractedSamplerConstructor

open Aeneas Aeneas.Std
open hasteboots_sampler

theorem leading_value (x : U128) (positive : x.val ≠ 0) :
    (core.num.U128.leading_zeros x).val = 128 - Nat.log 2 x.val - 1 := by
  have nonzero : x.bv ≠ 0 := by
    intro zero
    apply positive
    change x.bv.toNat = 0
    rw [zero]
    rfl
  change (BitVec.ofNat 32 (Aeneas.Std.BitVec.leadingZeros x.bv)).toNat = _
  rw [Aeneas.Std.BitVec.leadingZeros, ite_eq_right nonzero, BitVec.toNat_ofNat, UScalar.bv_toNat]
  exact Nat.mod_eq_of_lt (by omega)

theorem constructor_exact (p : U128) (valid : 1 < p.val) :
    ∃ sampler, CanonicalSampler.new p = .ok sampler ∧ sampler.p = p ∧
      sampler.mask.val = 2 ^ (p.val - 1).size - 1 ∧
      sampler.bytes.val = ((p.val - 1).size + 7) / 8 := by
  let width := (p.val - 1).size
  have inputFits : p.val < 2 ^ 128 := p.bv.isLt
  have widthFits : width ≤ 128 := Nat.size_le.mpr (by omega)
  obtain ⟨before, sub, beforeVal, _⟩ := WP.spec_imp_exists (UScalar.sub_spec
    (x := p) (y := 1#u128) (by change 1 ≤ p.val; omega))
  change before.val = p.val - 1 at beforeVal
  have nonzero : before.val ≠ 0 := by omega
  have leading := leading_value before nonzero
  rw [beforeVal] at leading
  have low := Nat.lt_size.mpr (Nat.pow_log_le_self 2 (by omega : p.val - 1 ≠ 0))
  have high := Nat.size_le.mpr (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (p.val - 1))
  have logWidth : width = Nat.log 2 (p.val - 1) + 1 := by dsimp only [width]; omega
  let z := core.num.U128.leading_zeros before
  have zVal : z.val = 128 - width := by change (core.num.U128.leading_zeros before).val = _; omega
  obtain ⟨bits, subWidth, bitsVal, _⟩ := WP.spec_imp_exists (UScalar.sub_spec
    (x := core.num.U128.BITS) (y := z) (by change z.val ≤ 128; omega))
  change bits.val = 128 - z.val at bitsVal
  have bitsWidth : bits.val = width := by omega
  have mask : ∃ m : U128, (if bits = 128#u32 then .ok core.num.U128.MAX
      else do let i ← (1#u128 <<< bits); i - 1#u128) = .ok m ∧ m.val = 2 ^ width - 1 := by
    by_cases full : bits = 128#u32
    · have widthFull : width = 128 := bitsWidth.symm.trans (congrArg UScalar.val full)
      rw [ite_eq_left full]
      exact ⟨_, rfl, by rw [widthFull]; rfl⟩
    · have lt : width < 128 := by
        have unequal : width ≠ 128 := fun equal => full (UScalar.eq_of_val_eq (bitsWidth.trans equal))
        omega
      let shifted : U128 := ⟨((1 : BitVec 128) <<< width)⟩
      have shift : (1#u128 <<< bits) = .ok shifted := by
        change UScalar.shiftLeft (1#u128) bits.val = _
        rw [bitsWidth]
        unfold UScalar.shiftLeft
        exact ite_eq_left lt
      have shiftedVal : shifted.val = 2 ^ width := by
        change (((1 : BitVec 128) <<< width)).toNat = _
        rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
        change (1 * 2 ^ width) % 2 ^ 128 = _
        rw [one_mul, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) lt)]
      obtain ⟨result, done, resultVal, _⟩ := WP.spec_imp_exists (UScalar.sub_spec
        (x := shifted) (y := 1#u128) (by change 1 ≤ shifted.val; rw [shiftedVal]; exact Nat.succ_le_of_lt (by positivity)))
      rw [ite_eq_right full, shift]
      exact ⟨result, done, by change result.val = shifted.val - 1 at resultVal; rwa [shiftedVal] at resultVal⟩
  obtain ⟨mask, maskEq, maskVal⟩ := mask
  obtain ⟨q, div, qVal⟩ := UScalar.div_spec bits (y := 8#u32) (by decide)
  obtain ⟨r, rem, rVal⟩ := WP.spec_imp_exists (UScalar.rem_spec bits (y := 8#u32) (by decide))
  change q.val = bits.val / 8 at qVal
  change r.val = bits.val % 8 at rVal
  have ceil : ∃ b, core.num.U32.div_ceil bits 8#u32 = .ok b ∧ b.val = (width + 7) / 8 := by
    unfold core.num.U32.div_ceil
    simp only [div, rem, bind_tc_ok]
    by_cases extra : r > 0#u32
    · have extraNat : 0 < r.val := extra
      have addFits : q.val + (1#u32).val ≤ UScalar.max .U32 := by
        rw [UScalar.max]
        change q.val + 1 ≤ 4294967295
        omega
      obtain ⟨b, add, bVal⟩ := WP.spec_imp_exists (UScalar.add_spec (x := q) (y := 1#u32) addFits)
      change b.val = q.val + 1 at bVal
      rw [ite_eq_left extra]
      exact ⟨b, add, by omega⟩
    · have zero : ¬ 0 < r.val := extra
      rw [ite_eq_right extra]
      exact ⟨q, rfl, by omega⟩
  obtain ⟨b, ceil, bVal⟩ := ceil
  have small : b.val ≤ 16 := by omega
  obtain ⟨bytes, cast, bytesVal⟩ := WP.spec_imp_exists (UScalar.cast_inBounds_spec .Usize b
    (by
      rw [UScalar.max, UScalarTy.Usize_numBits_eq]
      rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> exact small.trans (by decide)))
  have asserted : massert (p > 1#u128) = .ok () := by
    unfold massert
    exact ite_eq_left (show p > 1#u128 from valid)
  refine ⟨⟨p, mask, bytes⟩, ?_, rfl, maskVal, bytesVal.trans bVal⟩
  calc
    CanonicalSampler.new p =
      ((if bits = 128#u32 then ok core.num.U128.MAX
        else do let shifted ← (1#u128 <<< bits); shifted - 1#u128) >>= fun calculatedMask => do
        let count ← core.num.U32.div_ceil bits 8#u32
        let pointerCount ← lift (UScalar.cast .Usize count)
        ok ⟨p, calculatedMask, pointerCount⟩) := by
      unfold CanonicalSampler.new
      have widthSub : core.num.U128.BITS - core.num.U128.leading_zeros before = Result.ok bits := subWidth
      simp only [asserted, bind_tc_ok, sub, lift, widthSub]
      split
      · rfl
      · rw [bind_assoc_eq]
    _ = _ := by rw [maskEq]; simp only [bind_tc_ok, ceil, cast]

end HasteBootsExtractedSamplerConstructor
