module
public import FormalProof4FHE.HasteBoots.NativeGoldPbsPublicInputs
public import FormalProof4FHE.HasteBoots.NativePublic
@[expose] public section

/-! The native public-input constructor computes the reference frontend:
whenever `NativeGoldPbsPublicInputs.build` succeeds at N=1024 and LWE
dimension 728, its rotation plan and initial accumulator are, entry by
entry, `NativePublic.frontend` of the two raw-word input ciphertexts read
through `goldValue`. Initial-accumulator words are compared as field values,
not as raw words. Nothing is claimed about when `build` succeeds, about the
output ciphertext, blind rotation, key switching, or any proof system. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldPbsFrontendMeaning
open NativeGoldPbsSetupWire (Config Statement)
open NativeFieldRepresentation (GoldWord goldValue)
open NativeFields (goldilocksModulus Goldilocks)
open NativeUsizeMessage (Usize)
open NativeGoldPbsPublicInputs (switch switches stepped low lut accumulate initial)

/-- Total raw-word ciphertext reader; positions past the list read zero. -/
def ciphertext (mask : List GoldWord) (body : GoldWord) : NativePublic.Ciphertext goldilocksModulus 728 :=
  ⟨fun index => goldValue (mask.getD index.val 0),goldValue body⟩

/-- The native scalar switch is the reference rounding of the canonical residue. -/
theorem switch_value (word : GoldWord) (after value : Usize) (computed : switch word after = some value) :
    value.val = NativePublic.switchScalar after.val (goldValue word) := by
  unfold switch at computed
  split at computed
  · cases Option.some.inj computed
    simp only [NativePublic.switchScalar,NativePublic.roundModulus,NativeFieldRepresentation.goldValue_val]
  · cases computed

/-- The native list switch acts entry by entry. -/
theorem switches_getD (after : Usize) (words : List GoldWord) (output : List Usize)
    (computed : switches after words = some output) (index : ℕ) (inside : index < words.length) :
    switch (words.getD index 0) after = some (output.getD index 0) := by
  induction words generalizing output index with
  | nil => cases inside
  | cons word rest ih =>
      obtain ⟨value,valueAt,mapped⟩ := Option.bind_eq_some_iff.mp computed
      obtain ⟨tail,later,same⟩ := Option.map_eq_some_iff.mp mapped
      cases same
      cases index with
      | zero => exact valueAt
      | succ index => exact ih tail later index (Nat.lt_of_succ_lt_succ inside)

/-- The plan's rotations are the switched mask at modulus `2n`. -/
theorem plan_rotations (n : Usize) (mask : List GoldWord) (out : NativeGoldPbsPublicInputs.Plan)
    (computed : NativeGoldPbsPublicInputs.plan n mask = some out) :
    ∃ twice : Usize, twice.val = 2*n.val ∧ switches twice mask = some out.rotations := by
  unfold NativeGoldPbsPublicInputs.plan at computed
  obtain ⟨twice,twiceAt,rest⟩ := Option.bind_eq_some_iff.mp computed
  obtain ⟨rotations,rotated,rest⟩ := Option.bind_eq_some_iff.mp rest
  split at rest
  · cases rest
  · obtain ⟨padded,_,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_,_,same⟩ := Option.bind_eq_some_iff.mp rest
    cases Option.some.inj same
    exact ⟨twice,NativeGoldPbsValidation.checked_spec _ _ twiceAt,rotated⟩

/-- Membership in the native strided range. -/
theorem mem_stepped (first last stride index : ℕ) (positive : 0 < stride) :
    index ∈ stepped first last stride ↔ first ≤ index ∧ index < last ∧ (index-first)%stride = 0 := by
  have split := Nat.div_add_mod (last-first) stride
  have remainder := Nat.mod_lt (last-first) positive
  have count (offset : ℕ) : offset < (last-first)/stride + (if (last-first)%stride = 0 then 0 else 1) ↔
      offset*stride < last-first := by
    constructor
    · intro bound
      have product : offset*stride ≤ stride*((last-first)/stride) ∨ offset = (last-first)/stride := by
        by_cases under : offset < (last-first)/stride
        · left
          rw [Nat.mul_comm stride]
          exact Nat.mul_le_mul_right stride under.le
        · right
          split at bound <;> omega
      rcases product with product | same
      · split at bound
        · have strict : offset < (last-first)/stride := by omega
          have := Nat.mul_lt_mul_of_pos_right strict positive
          rw [Nat.mul_comm ((last-first)/stride)] at this
          omega
        · omega
      · split at bound
        · omega
        · rw [same,Nat.mul_comm]
          omega
    · intro bound
      have under : offset*stride < ((last-first)/stride+1)*stride := by
        rw [Nat.add_mul,Nat.mul_comm ((last-first)/stride),Nat.one_mul]
        omega
      have weak := Nat.lt_of_mul_lt_mul_right under
      split
      · rename_i exact
        have strict : offset ≠ (last-first)/stride := by
          intro same
          rw [same,Nat.mul_comm] at bound
          omega
        omega
      · omega
  unfold stepped
  rw [List.mem_map]
  constructor
  · rintro ⟨offset,member,rfl⟩
    have bound := (count offset).mp (List.mem_range.mp member)
    refine ⟨Nat.le_add_right _ _,by omega,?_⟩
    rw [Nat.add_sub_cancel_left,Nat.mul_mod_left]
  · rintro ⟨lower,upper,divides⟩
    have whole := Nat.div_add_mod (index-first) stride
    rw [divides,Nat.add_zero,Nat.mul_comm] at whole
    refine ⟨(index-first)/stride,List.mem_range.mpr ((count _).mpr (by omega)),by omega⟩

/-- Entry of a buffer after an ordered run of constant writes. -/
theorem set_fold_get (indices : List ℕ) (word : GoldWord) (input : List GoldWord) (index : ℕ) :
    (indices.foldl (fun data position => data.set position word) input)[index]? =
      if index ∈ indices ∧ index < input.length then some word else input[index]? := by
  induction indices generalizing input with
  | nil => simp
  | cons head rest ih =>
      rw [List.foldl_cons,ih,List.length_set,List.getElem?_set]
      by_cases same : head = index
      · subst same
        by_cases inside : head < input.length
        · simp [inside]
        · simp [inside]
      · have other : index ≠ head := fun equal => same equal.symm
        simp [same,other]

theorem set_fold_length (indices : List ℕ) (word : GoldWord) (input : List GoldWord) :
    (indices.foldl (fun data position => data.set position word) input).length = input.length := by
  induction indices generalizing input with
  | nil => rfl
  | cons head rest ih => rw [List.foldl_cons,ih,List.length_set]

theorem goldValue_zero : goldValue (0 : GoldWord) = 0 := by
  simp [goldValue]

/-- Every word of the native LUT is the reference NAND LUT value. -/
theorem lut_value (n stride : Usize) (table : List GoldWord) (computed : lut n stride = some table)
    (size : ℕ) (same : n.val = size) (index : Fin size) :
    goldValue (table.getD index.val 0) = NativePublic.nandLut (q := goldilocksModulus) (n := size) stride.val index := by
  subst same
  obtain ⟨index,inside⟩ := index
  unfold lut at computed
  split at computed
  · cases computed
  · rename_i guard
    have positive : 0 < stride.val := by
      rcases Nat.eq_zero_or_pos stride.val with zero | positive
      · simp [zero] at guard
      · exact positive
    cases Option.some.inj computed
    have lowValue : goldValue low = ((goldilocksModulus/8 : ℕ) : ZMod goldilocksModulus) := rfl
    simp only [NativePublic.nandLut,List.getD_eq_getElem?_getD,set_fold_get,
      set_fold_length,List.length_replicate,mem_stepped _ _ _ _ positive,
      Nat.sub_zero,Nat.zero_le,true_and,inside,and_true,List.getElem?_replicate,ite_true]
    by_cases under : index < n.val/2+n.val/4
    · by_cases divides : index%stride.val = 0
      · simp [under,divides,Nat.not_le_of_gt under,lowValue]
      · simp [under,divides,Nat.not_le_of_gt under,goldValue_zero]
    · by_cases divides : (index-(n.val/2+n.val/4))%stride.val = 0
      · simp [under,divides,Nat.le_of_not_lt under,NativeGoldArithmetic.neg_value,lowValue]
      · simp [under,divides,goldValue_zero]

/-- One item's reference contribution to one accumulator slot. -/
def contribution (n rotation index : ℕ) (item : GoldWord × ℕ) : Goldilocks :=
  let target := (item.2+rotation)%(2*n)
  if target < n then
    if index = n+target then goldValue item.1 else 0
  else if index = target then -goldValue item.1 else 0

/-- The native ordered updates add each item's contribution to each slot. -/
theorem accumulate_value (n rotation : ℕ) (items : List (GoldWord × ℕ)) (input output : List GoldWord)
    (computed : accumulate n rotation items input = some output) (index : ℕ) :
    goldValue (output.getD index 0) =
      goldValue (input.getD index 0) + (items.map (contribution n rotation index)).sum := by
  induction items generalizing input with
  | nil =>
      cases Option.some.inj computed
      simp
  | cons item rest ih =>
      obtain ⟨value,position⟩ := item
      obtain ⟨prior,priorAt,later⟩ := Option.bind_eq_some_iff.mp computed
      rw [ih _ later,List.map_cons,List.sum_cons,← add_assoc]
      congr 1
      obtain ⟨inside,stored⟩ := List.getElem?_eq_some_iff.mp priorAt
      have priorValue : input.getD ((if (position+rotation)%(2*n) < n then n+(position+rotation)%(2*n)
          else (position+rotation)%(2*n))) 0 = prior := by
        rw [List.getD_eq_getElem?_getD,priorAt,Option.getD_some]
      simp only [contribution,List.getD_eq_getElem?_getD,List.getElem?_set] at priorValue ⊢
      by_cases small : (position+rotation)%(2*n) < n
      · simp only [small,ite_true] at inside priorValue ⊢
        by_cases here : n+(position+rotation)%(2*n) = index
        · subst here
          simp only [ite_true,inside,Option.getD_some,NativeGoldArithmetic.add_value]
          rw [priorValue]
        · have other : index ≠ n+(position+rotation)%(2*n) := fun equal => here equal.symm
          simp only [here,other,ite_false,add_zero]
      · simp only [small,ite_false] at inside priorValue ⊢
        by_cases here : (position+rotation)%(2*n) = index
        · subst here
          simp only [ite_true,inside,Option.getD_some,NativeGoldArithmetic.sub_value]
          rw [priorValue,sub_eq_add_neg]
        · have other : index ≠ (position+rotation)%(2*n) := fun equal => here equal.symm
          simp only [here,other,ite_false,add_zero]

/-- A sum over an indexed list is the sum over its positions. -/
theorem zipIdx_sum (table : List GoldWord) (term : GoldWord × ℕ → Goldilocks) :
    (table.zipIdx.map term).sum = ∑ position : Fin table.length, term (table[position],position.val) := by
  have listed : table.zipIdx = List.ofFn (fun position : Fin table.length => (table[position],position.val)) := by
    apply List.ext_getElem
    · simp
    · intro position first second
      simp
  rw [listed,List.map_ofFn,List.sum_ofFn]
  rfl

/-- The native initial accumulator is the reference scatter of the table's field values. -/
theorem initial_value (table : List GoldWord) (body : GoldWord) (output : List GoldWord)
    (computed : initial table body = some output) (n : ℕ) (size : table.length = n)
    (reference : Fin n → Goldilocks) (agrees : ∀ position : Fin n, goldValue (table.getD position.val 0) = reference position)
    (index : Fin (2*n)) :
    goldValue (output.getD index.val 0) = NativePublic.initialAccumulator reference (goldValue body) index := by
  subst size
  obtain ⟨twice,twiceAt,next⟩ := Option.bind_eq_some_iff.mp computed
  have twiceValue := NativeGoldPbsValidation.checked_spec _ _ twiceAt
  split at next
  · cases next
  · obtain ⟨switched,switchedAt,initialized⟩ := Option.bind_eq_some_iff.mp next
    have switchedValue := switch_value _ _ _ switchedAt
    rw [accumulate_value _ _ _ _ _ initialized index.val,zipIdx_sum]
    have empty : goldValue ((List.replicate twice.val (0 : GoldWord)).getD index.val 0) = 0 := by
      rw [List.getD_eq_getElem?_getD,List.getElem?_replicate]
      split <;> exact goldValue_zero
    rw [empty,zero_add]
    unfold NativePublic.initialAccumulator NativePublic.initialRotation
    refine Finset.sum_congr rfl (fun position _ => ?_)
    have entry := agrees position
    rw [List.getD_eq_getElem _ _ position.isLt] at entry
    simp only [contribution,switchedValue,twiceValue,Fin.getElem_fin,entry]

/-- A successful native public-input build yields the reference frontend's
rotations exactly and its initial accumulator as field values. -/
theorem build_frontend (config : Config) (statement : Statement) (out : NativeGoldPbsPublicInputs.Output)
    (size : config.n.val = 1024) (dimension : config.lwe.val = 728)
    (computed : NativeGoldPbsPublicInputs.build config statement = some out) :
    out.plan.rotations.length = 728 ∧
    (∀ i : Fin 728, (out.plan.rotations.getD i.val 0).val =
      (NativePublic.frontend (n := 1024) config.lutStep.val (ciphertext statement.leftA.val statement.leftB)
        (ciphertext statement.rightA.val statement.rightB)).rotations i) ∧
    out.initial.length = 2*1024 ∧
    ∀ index : Fin (2*1024), goldValue (out.initial.getD index.val 0) =
      (NativePublic.frontend (n := 1024) config.lutStep.val (ciphertext statement.leftA.val statement.leftB)
        (ciphertext statement.rightA.val statement.rightB)).initial index := by
  obtain ⟨leftSize,rightSize,_,maskAt,planAt,lutAt,initialAt⟩ :=
    NativeGoldPbsPublicInputs.build_spec config statement out computed
  obtain ⟨twice,twiceValue,rotated⟩ := plan_rotations _ _ _ planAt
  have tableSize := NativeGoldPbsPublicInputs.lut_length _ _ _ lutAt
  have maskSize : out.mask.length = 728 := by
    rw [maskAt,List.length_map,List.length_zip,leftSize,rightSize,Nat.min_self,dimension]
  refine ⟨?_,?_,?_,?_⟩
  · rw [NativeGoldPbsPublicInputs.switches_length _ _ _ rotated,maskSize]
  · intro i
    have inside : i.val < out.mask.length := by rw [maskSize]; exact i.isLt
    have left : i.val < statement.leftA.val.length := by rw [leftSize,dimension]; exact i.isLt
    have right : i.val < statement.rightA.val.length := by rw [rightSize,dimension]; exact i.isLt
    have entry : out.mask.getD i.val 0 =
        NativeGoldArithmetic.add (statement.leftA.val.getD i.val 0) (statement.rightA.val.getD i.val 0) := by
      rw [List.getD_eq_getElem _ _ inside,List.getD_eq_getElem _ _ left,List.getD_eq_getElem _ _ right]
      simp only [maskAt,List.getElem_map,List.getElem_zip]
    rw [switch_value _ _ _ (switches_getD _ _ _ rotated i.val inside),entry,NativeGoldArithmetic.add_value,
      twiceValue,size]
    simp only [NativePublic.frontend,NativePublic.add,ciphertext,Pi.add_apply]
  · rw [NativeGoldPbsPublicInputs.initial_length _ _ _ initialAt,tableSize,size]
  · intro index
    rw [initial_value _ _ _ initialAt 1024 (tableSize.trans size)
      (NativePublic.nandLut (q := goldilocksModulus) (n := 1024) config.lutStep.val)
      (lut_value _ _ _ lutAt 1024 size) index,NativeGoldArithmetic.add_value]
    simp only [NativePublic.frontend,NativePublic.add,ciphertext]

end FormalProof4FHE.HasteBoots.NativeGoldPbsFrontendMeaning
