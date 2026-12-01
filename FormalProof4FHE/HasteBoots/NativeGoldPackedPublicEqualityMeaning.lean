module
public import FormalProof4FHE.HasteBoots.NativeGoldPackedPublicEquality
public import FormalProof4FHE.HasteBoots.PackedPublicEquality
@[expose] public section

/-! The actual raw public EQ computation equals the ordered field recurrence
and the fold of the original public mixed EQ table. No prover-chosen public
factor or separate terminal-correctness assumption is used. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldPackedPublicEqualityMeaning
open NativeFieldRepresentation (GoldWord goldValue)
open NativeFields (Goldilocks)
open NativeGoldCoefficientsQuery (Pair)
open NativeGoldPackedPublicEquality
open NativeGoldPackedMeaning (pairValue)
open scoped BigOperators Matrix
noncomputable section

private theorem zip_ofFn {A B : Type} {n : ℕ} (first : Fin n → A) (second : Fin n → B) :
    (List.ofFn first).zip (List.ofFn second) = List.ofFn (fun i => (first i,second i)) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.ofFn_succ,List.zip_cons_cons,ih]

private theorem zipWith_ofFn {A B C : Type} {n : ℕ} (f : A → B → C) (first : Fin n → A) (second : Fin n → B) :
    List.zipWith f (List.ofFn first) (List.ofFn second) = List.ofFn (fun i => f (first i) (second i)) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.ofFn_succ,List.zipWith_cons_cons,ih]

private theorem blend_map (point : GoldWord) (zero one : List GoldWord) :
    (blend point zero one).map goldValue = ((zero.map goldValue).zip (one.map goldValue)).map
      (fun pair => (1-goldValue point)*pair.1+goldValue point*pair.2) := by
  induction zero generalizing one with
  | nil => rfl
  | cons head rest ih =>
      cases one with
      | nil => rfl
      | cons value values =>
          simpa only [blend,List.zip_cons_cons,List.map_cons,NativeGoldArithmetic.add_value,
            NativeGoldArithmetic.mul_value,NativeGoldArithmetic.sub_value,show goldValue 1 = 1 from rfl] using
            congrArg (fun tail => ((1-goldValue point)*goldValue head+goldValue point*goldValue value) :: tail) (ih values)

theorem blend_value (width : ℕ) (point : GoldWord) (zero one : List GoldWord) (left right : Fin width → Goldilocks)
    (zeroValue : zero.map goldValue = List.ofFn left) (oneValue : one.map goldValue = List.ofFn right) :
    (blend point zero one).map goldValue = List.ofFn
      (fun lane => (1-goldValue point)*left lane+goldValue point*right lane) := by
  rw [blend_map,zeroValue,oneValue,zip_ofFn,List.map_ofFn]
  rfl

private theorem addVector_map (total vector : List GoldWord) (size : total.length = vector.length) :
    (addVector total vector).map goldValue = List.zipWith (·+·) (total.map goldValue) (vector.map goldValue) := by
  induction total generalizing vector with
  | nil => have empty : vector = [] := List.length_eq_zero_iff.mp size.symm; subst vector; rfl
  | cons head rest ih =>
      cases vector with
      | nil => simp only [List.length_cons,List.length_nil] at size; omega
      | cons value values =>
          simpa only [addVector,List.map_cons,List.zipWith_cons_cons,NativeGoldArithmetic.add_value] using
            congrArg (fun tail => (goldValue head+goldValue value)::tail)
              (ih values (by simpa only [List.length_cons,Nat.add_right_cancel_iff] using size))

theorem addVector_value (width : ℕ) (total vector : List GoldWord) (left right : Fin width → Goldilocks)
    (totalValue : total.map goldValue = List.ofFn left) (vectorValue : vector.map goldValue = List.ofFn right) :
    (addVector total vector).map goldValue = List.ofFn (left+right) := by
  have size : total.length = vector.length := by
    have first := congrArg List.length totalValue
    have second := congrArg List.length vectorValue
    simp only [List.length_map,List.length_ofFn] at first second
    exact first.trans second.symm
  rw [addVector_map total vector size,totalValue,vectorValue,zipWith_ofFn]
  rfl

/-- The matrix coefficients are read from the actual validated raw pair. -/
theorem step_value (width : ℕ) (point : GoldWord) (pair : Pair)
    (valid : NativeGoldMatrix.validate pair.zero width = true ∧ NativeGoldMatrix.validate pair.one width = true)
    (vector : List GoldWord) (entries : Fin width → Goldilocks) (encoded : vector.map goldValue = List.ofFn entries) :
    (step width point pair vector).map (List.map goldValue) = some (List.ofFn
      (PackedPublicEquality.step (pairValue width pair) (goldValue point) entries)) := by
  have size : vector.length = width := by
    have lengths := congrArg List.length encoded
    simpa only [List.length_map,List.length_ofFn] using lengths
  let raw : Fin width → GoldWord := fun index => vector[index.val]'(by rw [size]; exact index.isLt)
  have rawEq : List.ofFn raw = vector := by
    apply List.ext_getElem (by simpa only [List.length_ofFn] using size.symm)
    intro index inside other
    simp only [List.getElem_ofFn,raw]
  have fields : (fun index => goldValue (raw index)) = entries := by
    apply List.ofFn_injective
    change List.ofFn (goldValue ∘ raw) = List.ofFn entries
    rw [←List.map_ofFn,rawEq]
    exact encoded
  have zero := NativeGoldMatrixMeaning.apply_value width pair.zero valid.1 raw
  have one := NativeGoldMatrixMeaning.apply_value width pair.one valid.2 raw
  rw [rawEq,fields,←NativeGoldMatrixWeights.value_checked width pair.zero valid.1] at zero
  rw [rawEq,fields,←NativeGoldMatrixWeights.value_checked width pair.one valid.2] at one
  obtain ⟨zeroWords,zeroRead,zeroMeaning⟩ := Option.map_eq_some_iff.mp zero
  obtain ⟨oneWords,oneRead,oneMeaning⟩ := Option.map_eq_some_iff.mp one
  rw [step,zeroRead,oneRead,Option.bind_some,Option.map_some]
  have result := blend_value width point zeroWords oneWords _ _ zeroMeaning oneMeaning
  apply congrArg some
  exact result

def pointValues (width : ℕ) (query : List Pair) (points : Fin query.length → GoldWord) :
    Fin (query.map (pairValue width)).length → Goldilocks :=
  fun index => goldValue (points ⟨index.val,by simpa only [List.length_map] using index.isLt⟩)

theorem walk_value (width : ℕ) (query : List Pair)
    (valid : ∀ pair ∈ query, NativeGoldMatrix.validate pair.zero width = true ∧ NativeGoldMatrix.validate pair.one width = true)
    (points : List GoldWord) (offset : ℕ) (point : Fin query.length → GoldWord)
    (getters : ∀ index, points[offset+index.val]? = some (point index))
    (vector : List GoldWord) (entries : Fin width → Goldilocks) (encoded : vector.map goldValue = List.ofFn entries) :
    (walk width points query offset vector).map (List.map goldValue) = some (List.ofFn
      (PackedPublicEquality.evaluateSingle (query.map (pairValue width)) (pointValues width query point) entries)) := by
  induction query generalizing offset vector entries with
  | nil => exact congrArg some encoded
  | cons pair tail ih =>
      have head := getters ⟨0,by simp only [List.length_cons]; omega⟩
      simp only [Nat.add_zero] at head
      have next := step_value width (point ⟨0,by simp only [List.length_cons]; omega⟩) pair
        (valid pair List.mem_cons_self) vector entries encoded
      obtain ⟨nextWords,nextRead,nextMeaning⟩ := Option.map_eq_some_iff.mp next
      have tailGetters (index : Fin tail.length) : points[offset+1+index.val]? = some (point index.succ) := by
        rw [show offset+1+index.val = offset+(index.val+1) by omega]
        exact getters index.succ
      have later := ih (fun entry member => valid entry (List.mem_cons_of_mem pair member))
        (offset+1) (fun index => point index.succ) tailGetters nextWords _ nextMeaning
      rw [walk,head,Option.bind_some,nextRead,Option.bind_some]
      exact later

theorem column_value (width : ℕ) (mixing : Fin width → Fin width → GoldWord) (index : Fin width) :
    (column width (List.ofFn (fun row => List.ofFn (mixing row))).flatten index).map (List.map goldValue) =
      some (List.ofFn (fun row => goldValue (mixing row index))) := by
  have atRow (row : Fin width) :
      (((List.ofFn (fun row => List.ofFn (mixing row))).flatten)[row.val*width+index.val]?).map goldValue =
        some (goldValue (mixing row index)) := by
    have bound := NativeGoldMatrixMeaning.address_bound width row index
    have address : (⟨row.val*width+index.val,bound⟩ : Fin (width*width)) = finProdFinEquiv (row,index) := by
      apply Fin.ext
      change row.val*width+index.val = index.val+width*row.val
      ac_rfl
    rw [NativeGoldPackedMeaning.flatten_ofFn]
    simp only [List.getElem?_ofFn,dite_eq_left bound,address,Equiv.symm_apply_apply,Option.map_some]
  have actual := NativeGoldLagrangeWeights.mapM_project (List.ofFn (fun row : Fin width => row))
    (fun row => ((List.ofFn (fun row => List.ofFn (mixing row))).flatten)[row.val*width+index.val]?) goldValue
    (fun row => goldValue (mixing row index)) (fun row _ => atRow row)
  simpa only [column,List.map_ofFn,Function.comp_def] using actual

def columnValue (width : ℕ) (query : List Pair) (points : Fin width → Fin query.length → GoldWord)
    (mixing : Fin width → Fin width → GoldWord) (index : Fin width) : Fin width → Goldilocks :=
  PackedPublicEquality.evaluateSingle (query.map (pairValue width)) (pointValues width query (points index))
    (fun lane => goldValue (mixing lane index))

theorem columns_value (width : ℕ) (query : List Pair)
    (valid : ∀ pair ∈ query, NativeGoldMatrix.validate pair.zero width = true ∧ NativeGoldMatrix.validate pair.one width = true)
    (points : Fin width → Fin query.length → GoldWord) (mixing : Fin width → Fin width → GoldWord)
    (indices : List (Fin width)) (total : List GoldWord) (entries : Fin width → Goldilocks)
    (encoded : total.map goldValue = List.ofFn entries) :
    (columns width (List.ofFn (fun index => List.ofFn (points index)))
      (List.ofFn (fun row => List.ofFn (mixing row))).flatten query indices total).map (List.map goldValue) =
      some (List.ofFn (entries+(indices.map (columnValue width query points mixing)).sum)) := by
  induction indices generalizing total entries with
  | nil => simpa only [columns,Option.map_some,List.map_nil,List.sum_nil,add_zero] using congrArg some encoded
  | cons index rest ih =>
      obtain ⟨vector,columnRead,columnMeaning⟩ := Option.map_eq_some_iff.mp (column_value width mixing index)
      have getters (position : Fin query.length) : (List.ofFn (points index))[0+position.val]? = some (points index position) := by
        simp only [Nat.zero_add,List.getElem?_ofFn,dite_eq_left position.isLt]
      have walked := walk_value width query valid (List.ofFn (points index)) 0 (points index) getters vector _ columnMeaning
      obtain ⟨result,walkRead,walkMeaning⟩ := Option.map_eq_some_iff.mp walked
      have added := addVector_value width total result entries (columnValue width query points mixing index) encoded walkMeaning
      have later := ih (addVector total result) (entries+columnValue width query points mixing index) added
      rw [columns,List.getElem?_ofFn,dite_eq_left index.isLt,Option.bind_some,columnRead,Option.bind_some,walkRead,Option.bind_some]
      simpa only [List.map_cons,List.sum_cons,add_assoc] using later

/-- The public raw terminal is fixed by the original mixing words, equality
points and ordered raw query. No public-value equality is an assumption. -/
theorem evaluate_value (width : ℕ) (query : List Pair)
    (valid : ∀ pair ∈ query, NativeGoldMatrix.validate pair.zero width = true ∧ NativeGoldMatrix.validate pair.one width = true)
    (points : Fin width → Fin query.length → GoldWord) (mixing : Fin width → Fin width → GoldWord) :
    (evaluate width (List.ofFn (fun index => List.ofFn (points index)))
      (List.ofFn (fun row => List.ofFn (mixing row))).flatten query).map (List.map goldValue) = some (List.ofFn
        (PackedPublicEquality.evaluatePublic (query.map (pairValue width))
          (fun index => pointValues width query (points index)) (fun lane index => goldValue (mixing lane index)))) := by
  have zeros : (List.replicate width (0 : GoldWord)).map goldValue = List.ofFn (0 : Fin width → Goldilocks) := by
    apply List.ext_getElem (by simp)
    intro index inside other
    simp only [List.getElem_map,List.getElem_replicate,List.getElem_ofFn,Pi.zero_apply,show goldValue 0 = 0 from rfl]
  have actual := columns_value width query valid points mixing (List.ofFn (fun index : Fin width => index)) _ _ zeros
  simpa only [evaluate,List.map_ofFn,Function.comp_def,Fin.sum_ofFn,zero_add,columnValue,PackedPublicEquality.evaluatePublic] using actual

/-- This is the fold of the native public mixed EQ table, rather than a
separately supplied terminal factor. Matrix and coordinate order are fixed. -/
theorem native_fold_value (width : ℕ) (query : List Pair)
    (valid : ∀ pair ∈ query, NativeGoldMatrix.validate pair.zero width = true ∧ NativeGoldMatrix.validate pair.one width = true)
    (points : Fin width → Fin query.length → GoldWord) (mixing : Fin width → Fin width → GoldWord) :
    (evaluate width (List.ofFn (fun index => List.ofFn (points index)))
      (List.ofFn (fun row => List.ofFn (mixing row))).flatten query).map (List.map goldValue) = some (List.ofFn
        (FlatMatrixFold.foldAll (query.map (pairValue width)) (PackedPublicEquality.nativeMixedTable
          (fun index => pointValues width query (points index)) (fun lane index => goldValue (mixing lane index))))) := by
  rw [PackedPublicEquality.native_fold_eq_evaluatePublic]
  exact evaluate_value width query valid points mixing

end
end FormalProof4FHE.HasteBoots.NativeGoldPackedPublicEqualityMeaning
