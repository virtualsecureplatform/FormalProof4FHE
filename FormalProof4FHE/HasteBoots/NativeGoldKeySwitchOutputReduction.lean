module
public import FormalProof4FHE.HasteBoots.NativeGoldKeySwitchMeaning
@[expose] public section

/-! A wrong corrected key-switch output forces a wrong canonical increment
or a nonzero scalar extraction cell of the actual constructed public tables.
This deterministic bridge does not assume that verifier acceptance proves
either source truth or polynomial truth, and gives no probability bound. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldKeySwitchOutputReduction
open NativeGoldKeySwitchWire (Input)
open NativeGoldPackedFold (Table)
open NativeGoldKeySwitchMeaning (address address_bound cipher output)
open NativeFieldRepresentation (goldValue)
open NativeFields (Goldilocks goldilocksModulus)
open NativeBlindRotation (Cipher)

def flat (n : ℕ) (increment : Cipher goldilocksModulus n) (position : Fin (2*n)) : Goldilocks :=
  if small : position.val < n then increment false ⟨position.val,small⟩
  else increment true ⟨position.val-n,by have := position.isLt; omega⟩
theorem flat_address (n : ℕ) (increment : Cipher goldilocksModulus n) (half : Bool) (index : Fin n) :
    flat n increment ⟨address n half index,address_bound _ _ _⟩ = increment half index := by
  cases half
  · simp only [flat,address,Bool.false_eq_true,ite_false,Nat.zero_add,dite_eq_left index.isLt]
  · have notSmall : ¬n+index.val < n := by omega
    simp only [flat,address,ite_true,dite_eq_right notSmall,Nat.add_sub_cancel_left]
def cell (ctx : Input) (tables : Table × Table) (increment : Cipher goldilocksModulus ctx.key.config.n.val)
    (position : Fin (2*ctx.key.config.n.val)) : Option Goldilocks :=
  (tables.1.values[position.val]?).bind (fun mask =>
    (tables.2.values[position.val]?).map (fun target => flat _ increment position*goldValue mask-goldValue target))
theorem cell_at (ctx : Input) (tables : Table × Table) (increment : Cipher goldilocksModulus ctx.key.config.n.val)
    (maskSize : tables.1.values.length = 2*ctx.key.config.n.val) (targetSize : tables.2.values.length = 2*ctx.key.config.n.val)
    (half : Bool) (index : Fin ctx.key.config.n.val) :
    cell ctx tables increment ⟨address _ half index,address_bound _ _ _⟩ =
      some (increment half index*cipher _ tables.1.values maskSize half index-cipher _ tables.2.values targetSize half index) := by
  have maskBound : address _ half index < tables.1.values.length := by rw [maskSize]; exact address_bound _ _ _
  have targetBound : address _ half index < tables.2.values.length := by rw [targetSize]; exact address_bound _ _ _
  simp only [cell,List.getElem?_eq_getElem maskBound,List.getElem?_eq_getElem targetBound,Option.bind_some,Option.map_some,flat_address,cipher]

theorem extraction_of_cells (ctx : Input) [NeZero ctx.key.config.n.val] (tables : Table × Table)
    (shape : ctx.key.config.lwe.val ≤ ctx.key.config.n.val) (large : 2 ≤ ctx.key.config.n.val)
    (computed : NativeGoldKeySwitchTables.extraction ctx = some tables) (increment : Cipher goldilocksModulus ctx.key.config.n.val) :
    ∃ (accSize : ctx.accumulator.val.length = 2*ctx.key.config.n.val) (outSize : ctx.outputA.val.length = ctx.key.config.lwe.val),
      (∀ position, cell ctx tables increment position = some 0) →
      output ctx outSize = NativeKeySwitch.extract shape
        (NativeKeySwitch.initial (NativePBS.bias (cipher _ ctx.accumulator.val accSize))+increment) := by
  obtain ⟨accSize,outSize,first,_,_,_,_,firstAt,_⟩ := NativeGoldKeySwitchWrites.extraction_origin ctx tables computed
  have positive : 0 < ctx.key.config.lwe.val := by
    rw [←outSize]
    exact List.length_pos_of_mem (List.mem_of_getElem? firstAt)
  obtain ⟨bias,lut,lutAt,biasAt,facts⟩ := NativeGoldKeySwitchLayout.constructed ctx tables shape computed
  have biasValue := (NativeGoldNandBias.value _ _ _ large lutAt biasAt).2
  have mask := NativeGoldKeySwitchMeaning.mask_eq ctx tables bias facts
  have target := NativeGoldKeySwitchMeaning.target_eq ctx tables bias positive accSize outSize biasValue facts
  refine ⟨accSize,outSize,?_⟩
  intro cells
  have masked : KeySwitchExtraction.Masked positive (NativePBS.bias (cipher _ ctx.accumulator.val accSize)) increment (output ctx outSize) := by
    intro half index
    have actual := cell_at ctx tables increment facts.maskLength facts.targetLength half index
    have zero := Option.some.inj (actual.symm.trans (cells ⟨address _ half index,address_bound _ _ _⟩))
    rw [mask,target] at zero
    exact sub_eq_zero.mp zero
  exact CanonicalKeySwitch.extract_of_constraints shape _ _ _ (KeySwitchExtraction.extraction_of_masked shape positive _ _ _ masked)
theorem wrong_output_false_cell (ctx : Input) [NeZero ctx.key.config.n.val] (tables : Table × Table)
    (shape : ctx.key.config.lwe.val ≤ ctx.key.config.n.val) (large : 2 ≤ ctx.key.config.n.val)
    (computed : NativeGoldKeySwitchTables.extraction ctx = some tables) (increment : Cipher goldilocksModulus ctx.key.config.n.val) :
    ∃ (accSize : ctx.accumulator.val.length = 2*ctx.key.config.n.val) (outSize : ctx.outputA.val.length = ctx.key.config.lwe.val),
      output ctx outSize ≠ NativeKeySwitch.extract shape
        (NativeKeySwitch.initial (NativePBS.bias (cipher _ ctx.accumulator.val accSize))+increment) →
      ∃ position, cell ctx tables increment position ≠ some 0 := by
  classical
  obtain ⟨accSize,outSize,correct⟩ := extraction_of_cells ctx tables shape large computed increment
  refine ⟨accSize,outSize,?_⟩
  intro wrong
  by_contra absent
  push Not at absent
  exact wrong (correct absent)
theorem wrong_canonical_output (ctx : Input) [NeZero ctx.key.config.n.val] (tables : Table × Table)
    (shape : ctx.key.config.lwe.val ≤ ctx.key.config.n.val) (large : 2 ≤ ctx.key.config.n.val)
    (computed : NativeGoldKeySwitchTables.extraction ctx = some tables) (increment : Cipher goldilocksModulus ctx.key.config.n.val)
    (bits : ℕ) {levels : ℕ} (key : NativeKeySwitch.Key goldilocksModulus ctx.key.config.n.val levels) :
    ∃ (accSize : ctx.accumulator.val.length = 2*ctx.key.config.n.val) (outSize : ctx.outputA.val.length = ctx.key.config.lwe.val),
      output ctx outSize ≠ NativeKeySwitch.extract shape
        (CanonicalKeySwitch.switch bits key (NativePBS.bias (cipher _ ctx.accumulator.val accSize))) →
      increment ≠ CanonicalKeySwitch.increment bits key ((NativePBS.bias (cipher _ ctx.accumulator.val accSize)) false) ∨
        ∃ position, cell ctx tables increment position ≠ some 0 := by
  classical
  obtain ⟨accSize,outSize,detects⟩ := wrong_output_false_cell ctx tables shape large computed increment
  refine ⟨accSize,outSize,?_⟩
  intro wrong
  by_cases product : increment = CanonicalKeySwitch.increment bits key ((NativePBS.bias (cipher _ ctx.accumulator.val accSize)) false)
  · right
    apply detects
    simpa only [CanonicalKeySwitch.switch,←product] using wrong
  · exact Or.inl product

end FormalProof4FHE.HasteBoots.NativeGoldKeySwitchOutputReduction
