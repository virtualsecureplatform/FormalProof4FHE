module
public import FormalProof4FHE.HasteBoots.NativeGoldRadixRequestValidity
public import FormalProof4FHE.HasteBoots.RadixCanonicity
public import FormalProof4FHE.HasteBoots.LookupTupleTest
@[expose] public section

/-! The original native division loop and comparison table have their integer
radix meaning. Ordered raw rows and source addresses are retained; field-valued
membership is interpreted without replacing the public table or its words. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldRadixComparison
open NativeGoldRadixBinding (Config count)
open NativeGoldPbsDigits (radix)
open NativePrefixCodec (Vector)
open NativeLookupRequestWire (Row Table Request)
open NativeUsizeMessage (Usize)
open NativeFields (Goldilocks goldilocksModulus)
open NativeFieldRepresentation (goldValue)
noncomputable section

private theorem loop_enough (base : ℕ) (large : 2 ≤ base) (x : ℕ) :
    x < base ^ NativeGoldPbsDigits.loop base large x := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    cases x with
    | zero => simp [NativeGoldPbsDigits.loop]
    | succ x =>
      have smaller : (x+1)/base < x+1 := Nat.div_lt_self (Nat.succ_pos _) (by omega)
      have bound := ih _ smaller
      rw [NativeGoldPbsDigits.loop,pow_succ]
      exact (Nat.div_lt_iff_lt_mul (by omega : 0 < base)).mp bound

theorem count_enough (config : Config) (digits : Usize) (computed : count config = some digits) :
    1 < radix config.bits ∧ radix config.bits < goldilocksModulus ∧
      goldilocksModulus-1 < (radix config.bits)^digits.val := by
  obtain ⟨valid,same,_,_⟩ := NativeGoldPbsDigits.count_spec _ _ _ _ computed
  have large := NativeGoldPbsDigits.radix_large config.bits valid.1
  refine ⟨by omega,valid.2.2.2.2.1,?_⟩
  rw [same]
  exact loop_enough _ _ _

private theorem iterate_div (base n x : ℕ) : (Nat.iterate (fun value => value/base) n x) = x/base^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply',ih,Nat.div_div_eq_div_mul,pow_succ]

theorem modulus_digit (config : Config) (limb : ℕ) :
    NativeGoldRadixConstruction.modulusDigit config limb = RadixCanonicity.modulusDigit goldilocksModulus (radix config.bits) limb := by
  unfold NativeGoldRadixConstruction.modulusDigit RadixCanonicity.modulusDigit
  rw [iterate_div]

def rowValue (row : Row) : Fin 3 → Goldilocks := fun column => goldValue (row.val[column.val]?.getD 0)

private theorem word_value (n : ℕ) (small : n < goldilocksModulus) :
    goldValue (NativePrimeRequest.goldWord n) = (n : Goldilocks) := by
  unfold goldValue
  rw [NativePrimeRequest.goldWord_exact n small]

theorem row_value (bound digit incoming : ℕ) (digitSmall : digit < goldilocksModulus) (incomingSmall : incoming < goldilocksModulus) :
    rowValue (NativeGoldRadixConstruction.row bound digit incoming) =
      ![(digit : Goldilocks),(incoming : Goldilocks),((if bound < digit+incoming then 1 else 0 : ℕ) : Goldilocks)] := by
  funext column
  fin_cases column
  · change goldValue (NativePrimeRequest.goldWord digit) = (digit : Goldilocks)
    exact word_value digit digitSmall
  · change goldValue (NativePrimeRequest.goldWord incoming) = (incoming : Goldilocks)
    exact word_value incoming incomingSmall
  · change goldValue (if bound < digit+incoming then 1 else 0) = ((if bound < digit+incoming then 1 else 0 : ℕ) : Goldilocks)
    split_ifs <;> rfl

private theorem enumeration (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem (by simp)
  intro i left right
  simp

theorem table_rows (config : Config) (digits : Usize) (computed : count config = some digits) (limb : ℕ) :
    (NativeGoldRadixConstruction.tableRows config limb).map rowValue =
      RadixCanonicity.table goldilocksModulus (radix config.bits) (RadixCanonicity.modulusDigit goldilocksModulus (radix config.bits) limb) := by
  have small := (count_enough config digits computed).2.1
  unfold NativeGoldRadixConstruction.tableRows RadixCanonicity.table
  rw [modulus_digit,←enumeration (radix config.bits),List.map_flatMap,List.flatMap_map]
  congr 1
  funext digit
  change [rowValue (NativeGoldRadixConstruction.row _ digit.val 0),rowValue (NativeGoldRadixConstruction.row _ digit.val 1)] =
    [![(digit.val : Goldilocks),0,((if _ < digit.val+0 then 1 else 0 : ℕ) : Goldilocks)],
      ![(digit.val : Goldilocks),1,((if _ < digit.val+1 then 1 else 0 : ℕ) : Goldilocks)]]
  rw [row_value _ _ _ (digit.isLt.trans small) (by decide),row_value _ _ _ (digit.isLt.trans small) (by decide)]
  simp only [Nat.cast_zero,Nat.cast_one]

private theorem columns (config : Config) (limb : ℕ) (table : Table)
    (computed : NativeGoldRadixConstruction.comparisonTable config limb = some table) :
    NativeTupleLookupConfig.columns table.values = 3 := by
  obtain ⟨_,_,_,same⟩ := NativeGoldRadixConstruction.comparisonTable_spec config limb table computed
  unfold NativeTupleLookupConfig.columns Table.values
  rw [same]
  have positive : 0 < radix config.bits := Nat.pow_pos (by decide)
  cases value : radix config.bits with
  | zero => omega
  | succ n => simp [NativeGoldRadixConstruction.tableRows,value,List.range_succ_eq_map,NativeGoldRadixConstruction.row]

structure Spec (config : Config) (digits : Usize) (limb : Fin digits.val) (request : Request) : Prop where
  counted : count config = some digits
  logical : request.config.logicalLength = config.logicalLength
  repetitions : request.config.repetitions = config.repetitions
  slots : request.sourceSlots.val.map Fin.val = [limb.val,digits.val+limb.val,digits.val+limb.val+1]
  columns : request.toModel.columns = 3
  rows : request.config.table.val.map rowValue =
    RadixCanonicity.table goldilocksModulus (radix config.bits) (RadixCanonicity.modulusDigit goldilocksModulus (radix config.bits) limb.val)

theorem request (config : Config) (digits : Usize) (counted : count config = some digits) (limb : Fin digits.val) (out : Request)
    (computed : NativeGoldRadixConstruction.request config digits.val limb.val = some out) : Spec config digits limb out := by
  unfold NativeGoldRadixConstruction.request at computed
  obtain ⟨table,tableAt,rest⟩ := Option.bind_eq_some_iff.mp computed
  split at rest
  · obtain ⟨digit,digitAt,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨incoming,incomingAt,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨outgoing,outgoingAt,same⟩ := Option.map_eq_some_iff.mp rest
    cases same
    obtain ⟨_,_,_,tableRows⟩ := NativeGoldRadixConstruction.comparisonTable_spec config limb.val table tableAt
    refine ⟨counted,rfl,rfl,?_,columns config limb.val table tableAt,?_⟩
    · simp only [List.map_cons,List.map_nil]
      rw [NativeGoldPbsValidation.checked_spec _ _ digitAt,NativeGoldPbsValidation.checked_spec _ _ incomingAt,
        NativeGoldPbsValidation.checked_spec _ _ outgoingAt]
    · change table.val.map rowValue = _
      rw [tableRows]
      exact table_rows config digits counted limb.val
  · cases rest

def publicRow {config : Config} {digits : Usize} {limb : Fin digits.val} {request : Request}
    (spec : Spec config digits limb request) (row : Fin request.config.table.val.length) : Fin 3 → Goldilocks :=
  fun column => LookupTupleTest.publicRows request.toModel
    ⟨row.val,by simpa only [Request.toModel,Table.values,List.length_map] using row.isLt⟩ (Fin.cast spec.columns.symm column)

theorem public_row {config : Config} {digits : Usize} {limb : Fin digits.val} {request : Request}
    (spec : Spec config digits limb request) (row : Fin request.config.table.val.length) :
    publicRow spec row = rowValue (request.config.table.val.get row) := by
  funext column
  simp only [publicRow,LookupTupleTest.publicRows,Request.toModel,Table.values,List.get_eq_getElem,List.getElem_map,
    List.getElem?_map,rowValue]
  change ((request.config.table.val[row.val]'row.isLt).val[column.val]?.map goldValue).getD 0 =
    goldValue ((request.config.table.val[row.val]'row.isLt).val[column.val]?.getD 0)
  cases value : (request.config.table.val[row.val]'row.isLt).val[column.val]? with
  | none => simp [goldValue]
  | some word => rfl

theorem public_rows {config : Config} {digits : Usize} {limb : Fin digits.val} {request : Request}
    (spec : Spec config digits limb request) :
    List.ofFn (publicRow spec) = RadixCanonicity.table goldilocksModulus (radix config.bits)
      (RadixCanonicity.modulusDigit goldilocksModulus (radix config.bits) limb.val) := by
  have same : List.ofFn (publicRow spec) = request.config.table.val.map rowValue := by
    apply List.ext_getElem (by simp)
    intro i left right
    simpa only [List.getElem_ofFn,List.getElem_map,List.get_eq_getElem] using public_row spec ⟨i,by simpa only [List.length_map] using right⟩
  exact same.trans spec.rows

theorem membership {config : Config} {digits : Usize} {limb : Fin digits.val} {request : Request}
    (spec : Spec config digits limb request) (candidate : Fin 3 → Goldilocks) :
    candidate ∈ RadixCanonicity.table goldilocksModulus (radix config.bits)
        (RadixCanonicity.modulusDigit goldilocksModulus (radix config.bits) limb.val) ↔
      ∃ row, candidate = publicRow spec row := by
  rw [←public_rows spec]
  constructor
  · intro member
    obtain ⟨row,equal⟩ := List.mem_ofFn.mp member
    exact ⟨row,equal.symm⟩
  · rintro ⟨row,rfl⟩
    exact List.mem_ofFn.mpr ⟨row,rfl⟩

theorem values {config : Config} {digits : Usize} {limb : Fin digits.val} {request : Request}
    (spec : Spec config digits limb request) (candidate : Fin 3 → Goldilocks)
    (member : ∃ row, candidate = publicRow spec row) :
    (candidate 0).val < radix config.bits ∧ (candidate 1).val ≤ 1 ∧
      (candidate 2).val = if RadixCanonicity.modulusDigit goldilocksModulus (radix config.bits) limb.val <
        (candidate 0).val+(candidate 1).val then 1 else 0 := by
  have native := (membership spec candidate).mpr member
  have vector : ![candidate 0,candidate 1,candidate 2] = candidate := by
    funext column
    fin_cases column <;> rfl
  rw [←vector] at native
  have bounds := count_enough config digits spec.counted
  exact RadixCanonicity.table_values bounds.1 bounds.2.1 _ _ _ native

end
end FormalProof4FHE.HasteBoots.NativeGoldRadixComparison
