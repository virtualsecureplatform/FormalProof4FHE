module
public import FormalProof4FHE.HasteBoots.NativeGoldKeySwitchLayout
public import FormalProof4FHE.HasteBoots.NativeGoldNandBias
public import FormalProof4FHE.HasteBoots.KeySwitchExtraction
public import FormalProof4FHE.HasteBoots.NativePBS
@[expose] public section

/-! The actual raw extraction tables have the corrected coefficient-domain
mask/target semantics. Raw words retain their bytes; only bounded reads are
mapped into Goldilocks. The public body bias is included exactly once. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldKeySwitchMeaning
open NativeGoldKeySwitchWire (Input)
open NativeGoldPackedFold (Table)
open NativeGoldKeySwitchLayout (Facts)
open NativeFieldRepresentation (GoldWord goldValue)
open NativeFields (Goldilocks goldilocksModulus)
open NativeBlindRotation (Cipher)

def address (n : ℕ) (half : Bool) (index : Fin n) : ℕ := (if half then n else 0)+index.val
theorem address_bound (n : ℕ) (half : Bool) (index : Fin n) : address n half index < 2*n := by
  have inside := index.isLt
  cases half <;> simp only [address,Bool.false_eq_true,ite_false,ite_true] <;> omega
def cipher (n : ℕ) (words : List GoldWord) (size : words.length = 2*n) : Cipher goldilocksModulus n :=
  fun half index => goldValue (words[address n half index]'(by rw [size]; exact address_bound _ _ _))
def output (ctx : Input) (size : ctx.outputA.val.length = ctx.key.config.lwe.val) : NativePublic.Ciphertext goldilocksModulus ctx.key.config.lwe.val where
  mask i := goldValue (ctx.outputA.val[i.val]'(by rw [size]; exact i.isLt))
  body := goldValue ctx.outputB
theorem cipher_at (n : ℕ) (words : List GoldWord) (size : words.length = 2*n) (half : Bool) (index : Fin n) (value : GoldWord)
    (found : words[address n half index]? = some value) : cipher n words size half index = goldValue value := by
  have bound : address n half index < words.length := by rw [size]; exact address_bound _ _ _
  rw [List.getElem?_eq_getElem bound] at found
  exact congrArg goldValue (Option.some.inj found)
theorem output_at (ctx : Input) (size : ctx.outputA.val.length = ctx.key.config.lwe.val) (index : Fin ctx.key.config.lwe.val) (value : GoldWord)
    (found : ctx.outputA.val[index.val]? = some value) : (output ctx size).mask index = goldValue value := by
  have bound : index.val < ctx.outputA.val.length := by rw [size]; exact index.isLt
  rw [List.getElem?_eq_getElem bound] at found
  exact congrArg goldValue (Option.some.inj found)

theorem mask_eq (ctx : Input) (tables : Table × Table) (bias : GoldWord)
    (facts : Facts ctx tables bias) :
    cipher ctx.key.config.n.val tables.1.values facts.maskLength =
      KeySwitchExtraction.mask goldilocksModulus ctx.key.config.n.val ctx.key.config.lwe.val := by
  funext half index
  have inside := index.isLt
  cases half with
  | false =>
      by_cases zero : index.val = 0
      · have selected := cipher_at _ _ facts.maskLength false index 1 (by simpa only [address,Bool.false_eq_true,ite_false,Nat.zero_add,zero] using facts.maskZero)
        simpa only [KeySwitchExtraction.mask,Bool.false_eq_true,ite_false,zero,ite_true,goldValue,Fin.val_one,Nat.cast_one] using selected
      · by_cases selected : ctx.key.config.n.val-index.val < ctx.key.config.lwe.val
        · have raw := (facts.selected _ (by omega) selected).1
          have reversed : ctx.key.config.n.val-(ctx.key.config.n.val-index.val) = index.val := by omega
          rw [reversed] at raw
          have atIndex := cipher_at _ _ facts.maskLength false index 1 (by simpa only [address,Bool.false_eq_true,ite_false,Nat.zero_add] using raw)
          simpa only [KeySwitchExtraction.mask,Bool.false_eq_true,ite_false,zero,selected,ite_true,goldValue,Fin.val_one,Nat.cast_one] using atIndex
        · have raw := (facts.padding index.val (by omega) zero (by omega) (by omega)).1
          have atIndex := cipher_at _ _ facts.maskLength false index 0 (by simpa only [address,Bool.false_eq_true,ite_false,Nat.zero_add] using raw)
          simpa only [KeySwitchExtraction.mask,Bool.false_eq_true,ite_false,zero,selected,goldValue,Fin.val_zero,Nat.cast_zero] using atIndex
  | true =>
      by_cases zero : index.val = 0
      · have selected := cipher_at _ _ facts.maskLength true index 1 (by simpa only [address,ite_true,zero,Nat.add_zero] using facts.maskBody)
        simpa only [KeySwitchExtraction.mask,ite_true,zero,goldValue,Fin.val_one,Nat.cast_one] using selected
      · have raw := (facts.padding (ctx.key.config.n.val+index.val) (by omega) (by omega) (by omega) (by omega)).1
        have atIndex := cipher_at _ _ facts.maskLength true index 0 (by simpa only [address,ite_true] using raw)
        simpa only [KeySwitchExtraction.mask,ite_true,zero,ite_false,goldValue,Fin.val_zero,Nat.cast_zero] using atIndex

theorem target_eq (ctx : Input) [NeZero ctx.key.config.n.val] (tables : Table × Table) (bias : GoldWord)
    (positive : 0 < ctx.key.config.lwe.val)
    (accSize : ctx.accumulator.val.length = 2*ctx.key.config.n.val) (outSize : ctx.outputA.val.length = ctx.key.config.lwe.val)
    (biasValue : goldValue bias = (goldilocksModulus/8 : ℕ)) (facts : Facts ctx tables bias) :
    cipher ctx.key.config.n.val tables.2.values facts.targetLength =
      KeySwitchExtraction.target positive (NativePBS.bias (cipher ctx.key.config.n.val ctx.accumulator.val accSize)) (output ctx outSize) := by
  funext half index
  have inside := index.isLt
  cases half with
  | false =>
      by_cases zero : index.val = 0
      · let value := ctx.outputA.val[0]'(by rw [outSize]; exact positive)
        have valueAt : ctx.outputA.val[0]? = some value := List.getElem?_eq_getElem _
        have raw := facts.targetZero.trans valueAt
        have atIndex := cipher_at _ _ facts.targetLength false index value (by simpa only [address,Bool.false_eq_true,ite_false,Nat.zero_add,zero] using raw)
        simpa only [KeySwitchExtraction.target,Bool.false_eq_true,ite_false,zero,dite_true,output] using atIndex
      · by_cases selected : ctx.key.config.n.val-index.val < ctx.key.config.lwe.val
        · let reversed : Fin ctx.key.config.lwe.val := ⟨ctx.key.config.n.val-index.val,selected⟩
          let value := ctx.outputA.val[reversed.val]'(by rw [outSize]; exact reversed.isLt)
          have valueAt : ctx.outputA.val[reversed.val]? = some value := List.getElem?_eq_getElem _
          have raw := (facts.selected reversed.val (by dsimp only [reversed]; omega) selected).2
          have twice : ctx.key.config.n.val-reversed.val = index.val := by dsimp only [reversed]; omega
          rw [twice,valueAt,Option.map_some] at raw
          have atIndex := cipher_at _ _ facts.targetLength false index (NativeGoldArithmetic.neg value)
            (by simpa only [address,Bool.false_eq_true,ite_false,Nat.zero_add] using raw)
          have outAt := output_at ctx outSize reversed value valueAt
          simpa only [KeySwitchExtraction.target,Bool.false_eq_true,ite_false,zero,dite_false,selected,dite_true,
            NativeGoldArithmetic.neg_value,←outAt,reversed] using atIndex
        · have raw := (facts.padding index.val (by omega) zero (by omega) (by omega)).2
          have atIndex := cipher_at _ _ facts.targetLength false index 0 (by simpa only [address,Bool.false_eq_true,ite_false,Nat.zero_add] using raw)
          simpa only [KeySwitchExtraction.target,Bool.false_eq_true,ite_false,zero,dite_false,selected,goldValue,Fin.val_zero,Nat.cast_zero] using atIndex
  | true =>
      by_cases zero : index.val = 0
      · let body := ctx.accumulator.val[ctx.key.config.n.val]'(by rw [accSize]; omega)
        have bodyAt : ctx.accumulator.val[ctx.key.config.n.val]? = some body := List.getElem?_eq_getElem _
        have raw := facts.targetBody
        rw [bodyAt,Option.map_some] at raw
        have atIndex := cipher_at _ _ facts.targetLength true index _ (by simpa only [address,ite_true,zero,Nat.add_zero] using raw)
        have accAt := cipher_at _ _ accSize true (NativeKeySwitch.zeroIndex : Fin ctx.key.config.n.val) body
          (by simpa only [address,ite_true,NativeKeySwitch.zeroIndex,Nat.add_zero] using bodyAt)
        simp only [KeySwitchExtraction.target,ite_true,zero,output,NativePBS.bias,NativeKeySwitch.zeroIndex,Bool.true_and,
          Fin.val_mk,beq_self_eq_true,ite_true] at *
        rw [atIndex,NativeGoldArithmetic.sub_value,NativeGoldArithmetic.sub_value,biasValue]
        rw [show cipher ctx.key.config.n.val ctx.accumulator.val accSize true ⟨0,by exact Nat.pos_of_ne_zero (NeZero.ne _)⟩ = goldValue body from accAt]
        ring
      · have raw := (facts.padding (ctx.key.config.n.val+index.val) (by omega) (by omega) (by omega) (by omega)).2
        have atIndex := cipher_at _ _ facts.targetLength true index 0 (by simpa only [address,ite_true] using raw)
        simpa only [KeySwitchExtraction.target,ite_true,zero,ite_false,goldValue,Fin.val_zero,Nat.cast_zero] using atIndex

end FormalProof4FHE.HasteBoots.NativeGoldKeySwitchMeaning
