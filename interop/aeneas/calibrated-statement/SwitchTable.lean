namespace HasteBootsExtractedStatement
open FormalProof4FHE.HasteBoots

/-- The two halves of the native table constructor input agree with the
switching-key commitment line for every digit and polynomial coordinate. -/
theorem switch_table_line (k : PublicNttSlices) (digit : Fin 13) (i : Fin 1024) :
    let p := k.switching.val[digit.val]'(by rw [k.switchCount]; exact digit.isLt)
    let line := ConstructedGoldPbsSetupExists.line 1024 ((evaluationKey k).switching digit)
    nttValue (switchTableWords p)[i.val]! = line i.val ∧
      nttValue (switchTableWords p)[1024 + i.val]! = line (1024 + i.val) := by
  dsimp only
  let p := k.switching.val[digit.val]'(by rw [k.switchCount]; exact digit.isLt)
  have size : p.1.val.length = 1024 := (k.switchSize digit).1
  have low : i.val < p.1.val.length := by rw [size]; exact i.isLt
  change nttValue (p.1.val ++ p.2.val)[i.val]! = _ ∧ nttValue (p.1.val ++ p.2.val)[1024+i.val]! = _
  constructor
  · simp [getElem!_def, List.getElem?_append_left low, ConstructedGoldPbsSetupExists.line,
      i.isLt, evaluationKey, evaluationPair, p]
  · simp [getElem!_def, List.getElem?_append_right, size, ConstructedGoldPbsSetupExists.line,
      i.isLt, evaluationKey, evaluationPair, p]

/-- Extend a native switching table by zero to the domain used by the commitment grid. -/
def switchTableLine (k : PublicNttSlices) (digit : Fin 13) (position : Nat) : NativeFields.Goldilocks :=
  let p := k.switching.val[digit.val]'(by rw [k.switchCount]; exact digit.isLt)
  if position < 2048 then nttValue (switchTableWords p)[position]! else 0

theorem switch_table_line_eq (k : PublicNttSlices) (digit : Fin 13) :
    switchTableLine k digit = ConstructedGoldPbsSetupExists.line 1024 ((evaluationKey k).switching digit) := by
  funext pos
  by_cases low : pos < 1024
  · simpa only [switchTableLine, ite_eq_left (show pos < 2048 by omega)] using
      (switch_table_line k digit ⟨pos,low⟩).1
  by_cases inside : pos < 2048
  · let i : Fin 1024 := ⟨pos-1024,by omega⟩
    have atPos : 1024+i.val = pos := by dsimp [i]; omega
    simpa only [atPos, switchTableLine, ite_eq_left inside] using (switch_table_line k digit i).2
  · simp only [switchTableLine, ite_eq_right inside, ConstructedGoldPbsSetupExists.line, dite_eq_right low,
      dite_eq_right (show ¬ pos-1024 < 1024 by omega)]

/-- The packed row traversal reads the same cell and lane as the model grid.
The table extent also bounds the shifted index and the final flat address. -/
theorem switch_encoder_address (leftVars width cols left lane right : Nat)
    (hl : left < 2^leftVars) (hw : lane < width) (hr : right < cols)
    (shape : (2^leftVars * cols) * width = 2048) :
    let row := left * width + lane
    let cell := row / width + (right <<< leftVars)
    cell * width + row % width = (left + 2^leftVars * right) * width + lane ∧
      cell < 2048 ∧ cell * width + row % width < 2048 := by
  have positive : 0 < width := by omega
  have rowDiv : (left * width + lane) / width = left := by
    rw [Nat.mul_comm left width, Nat.mul_add_div positive, Nat.div_eq_of_lt hw, Nat.add_zero]
  have rowMod : (left * width + lane) % width = lane := by simp [Nat.add_mod, Nat.mod_eq_of_lt hw]
  dsimp only
  rw [rowDiv,rowMod,Nat.shiftLeft_eq,Nat.mul_comm right]
  have cellLt : left + 2 ^ leftVars * right < 2 ^ leftVars * cols := by
    calc
      _ < 2 ^ leftVars * (right+1) := by rw [Nat.mul_add_one]; omega
      _ ≤ _ := Nat.mul_le_mul_left _ hr
  have bound : (left + 2 ^ leftVars * right) * width + lane < 2048 := by
    calc
      _ < (left + 2 ^ leftVars * right + 1) * width := by rw [Nat.succ_mul]; exact Nat.add_lt_add_left hw _
      _ ≤ _ := shape ▸ Nat.mul_le_mul_right width cellLt
  exact ⟨rfl,by nlinarith [Nat.le_mul_of_pos_right (left + 2^leftVars*right) positive],bound⟩

private theorem enumerated_encoder_read {α β : Type} [Inhabited α]
    (words : List α) (read : α → β) (line : Nat → β) (size : words.length = 2048)
    (agrees : ∀ i < 2048, read words[i]! = line i)
    (leftVars width cols row right : Nat) (rowBound : row < 2^leftVars * width)
    (rightBound : right < cols) (shape : (2^leftVars * cols) * width = 2048) :
    let addr := (row / width + (right <<< leftVars)) * width + row % width
    addr < words.length ∧ read words[addr]! =
      line ((row / width + 2^leftVars * right) * width + row % width) := by
  have positive : 0 < width := by by_contra! h; simp_all
  have index := switch_encoder_address leftVars width cols (row / width) (row % width) right
    (Nat.div_lt_of_lt_mul (by simpa only [Nat.mul_comm width] using rowBound)) (Nat.mod_lt _ positive) rightBound shape
  dsimp only at index ⊢
  rw [Nat.div_add_mod'] at index
  exact ⟨size ▸ index.2.2, (agrees _ index.2.2).trans (congrArg line index.1)⟩

/-- Value supplied to the encoder for a row number enumerated by the native
parallel iterator and a column number enumerated by its inner iterator. -/
theorem switch_encoder_read (k : PublicNttSlices) (digit : Fin 13)
    (leftVars width cols row right : Nat) (rowBound : row < 2^leftVars * width)
    (rightBound : right < cols) (shape : (2^leftVars * cols) * width = 2048) :
    let p := k.switching.val[digit.val]'(by rw [k.switchCount]; exact digit.isLt)
    let addr := (row / width + (right <<< leftVars)) * width + row % width
    addr < (switchTableWords p).length ∧
      nttValue (switchTableWords p)[addr]! =
        ConstructedGoldPbsSetupExists.line 1024 ((evaluationKey k).switching digit)
          ((row / width + 2^leftVars * right) * width + row % width) := by
  dsimp only
  apply enumerated_encoder_read _ _ _ _ _ _ _ _ _ _ rowBound rightBound shape
  · let p := k.switching.val[digit.val]'(by rw [k.switchCount]; exact digit.isLt)
    change (switchTableWords p).length = 2048
    rw [switchTableWords, List.length_append, show p.1.val.length = 1024 from (k.switchSize digit).1,
      show p.2.val.length = 1024 from (k.switchSize digit).2]
  · intro i inside
    rw [← switch_table_line_eq]
    simp only [switchTableLine, ite_eq_left inside]

open ClassicalGoldRoleBundle ConstructedGoldPbsSetupExists in
/-- The entire native encoder input, in collection order, for a final-coefficients
row. The bundle itself supplies the required table extent. -/
theorem switch_encoder_row (bundle : Bundle) (k : PublicNttSlices) (digit : Fin 13)
    (left : Fin (2^(parameters bundle .finalCoefficients).leftVariables.val))
    (lane : Fin (parameters bundle .finalCoefficients).width.val) :
    let pp := parameters bundle .finalCoefficients
    let p := k.switching.val[digit.val]'(by rw [k.switchCount]; exact digit.isLt)
    let row := left.val * pp.width.val + lane.val
    List.ofFn (fun right : Fin pp.code.messageLength.val =>
      nttValue (switchTableWords p)[(row / pp.width.val + (right.val <<< pp.leftVariables.val)) *
        pp.width.val + row % pp.width.val]!) =
    List.ofFn (fun right => grid pp (line 1024 ((evaluationKey k).switching digit)) left right lane) := by
  dsimp only
  apply congrArg List.ofFn
  funext right
  let pp := parameters bundle .finalCoefficients
  have shape : 2^pp.leftVariables.val * pp.code.messageLength.val * pp.width.val = 2048 := by
    dsimp only [pp]
    rw [message_length, ← Nat.pow_add]
    exact layout bundle
  have addr := switch_encoder_address _ _ _ _ _ _ left.isLt lane.isLt right.isLt shape
  have rowBound : left.val * pp.width.val + lane.val < 2^pp.leftVariables.val * pp.width.val := by
    calc
      _ < (left.val + 1) * pp.width.val := by rw [Nat.succ_mul]; exact Nat.add_lt_add_left lane.isLt _
      _ ≤ _ := Nat.mul_le_mul_right _ left.isLt
  have read := (switch_encoder_read k digit _ _ _ _ _ rowBound right.isLt shape).2
  exact read.trans (congrArg (line 1024 ((evaluationKey k).switching digit))
    (by simpa only [Nat.shiftLeft_eq, Nat.mul_comm right.val] using addr.1))

open ClassicalGoldRoleBundle ConstructedGoldPbsExternalSetup ConstructedGoldPbsSetupExists in
/-- Replacing every switching commitment input by the extracted table preserves
the entire modeled sequence of root computations, including oracle effects. -/
theorem switch_table_roots (bundle : Bundle) (k : PublicNttSlices) :
    roots 13 (fun i => rootProgram (encodedPayload (parameters bundle .finalCoefficients)
      (column_fits bundle) (grid _ (switchTableLine k i)))) =
    roots 13 (fun i => rootProgram (encodedPayload (parameters bundle .finalCoefficients)
      (column_fits bundle) (grid _ (line 1024 ((evaluationKey k).switching i))))) := by
  simp only [switch_table_line_eq]

/-- Both native hash traversals take the same block from each encoded row.
The scratch copy and subsequent hash slice fit even in a short final tile. -/
theorem column_hash_copy_bounds (rows length block first count row column : Nat)
    (rowIn : row < rows) (columnIn : column < count) (tileIn : first + count ≤ length) :
    let stride := length * block
    let cells := rows * block
    let source := row * stride + first * block + column * block
    let target := column * cells + row * block
    source = row * stride + (first + column) * block ∧
      source + block ≤ rows * stride ∧
      column * cells ≤ target ∧ target + block ≤ (column + 1) * cells ∧
      (column + 1) * cells ≤ count * cells := by
  dsimp only
  have colEnd : (first + column + 1) * block ≤ length * block :=
    Nat.mul_le_mul_right _ (by omega)
  have rowEnd := Nat.mul_le_mul_right block rowIn
  refine ⟨by ring, ?_, Nat.le_add_right _ _, ?_, Nat.mul_le_mul_right _ columnIn⟩
  · calc
      _ = row * (length * block) + (first + column + 1) * block := by ring
      _ ≤ (row + 1) * (length * block) := by rw [Nat.succ_mul row]; exact Nat.add_le_add_left colEnd _
      _ ≤ _ := Nat.mul_le_mul_right _ rowIn
  · rw [Nat.succ_mul] at rowEnd ⊢
    omega

open NativeFieldRepresentation NativeFields in
/-- If the native encoded-word guard succeeds, collecting any column in
the direct branch produces exactly the stored zeros used by the shortcut. -/
theorem zero_shortcut_gather (encoded : List GoldWord) (rows length block column : Nat)
    (size : encoded.length = rows * (length * block)) (inside : column < length)
    (guarded : ∀ w ∈ encoded, w.val < goldilocksModulus ∧ goldValue w = goldValue 0) :
    (List.range rows).flatMap (fun row =>
      (encoded.drop (row*(length*block) + column*block)).take block) =
      List.replicate (rows*block) 0 := by
  have zeros : encoded = List.replicate encoded.length 0 := by
    apply List.ext_getElem
    · simp
    intro j hj _
    obtain ⟨bound,same⟩ := guarded _ (List.getElem_mem hj)
    simpa only [List.getElem_replicate] using goldValue_inj_of_canonical _ 0 bound (by decide) same
  have gather (indices : List Nat) (valid : ∀ r ∈ indices, r < rows) :
      indices.flatMap (fun row => (encoded.drop (row*(length*block) + column*block)).take block) =
        List.replicate (indices.length*block) 0 := by
    induction indices with
    | nil => simp
    | cons r rest ih =>
      have rowEnd := Nat.mul_le_mul_right (length*block) (valid r List.mem_cons_self)
      have colEnd := Nat.mul_le_mul_right block inside
      rw [Nat.succ_mul] at rowEnd colEnd
      have room : block ≤ encoded.length - (r*(length*block) + column*block) := by omega
      have part : (encoded.drop (r*(length*block) + column*block)).take block = List.replicate block 0 := by
        conv_lhs => rw [zeros]
        simp [List.drop_replicate,List.take_replicate,Nat.min_eq_left room]
      rw [List.flatMap_cons,part,ih (fun x hx => valid x (List.mem_cons_of_mem _ hx))]
      simp only [List.replicate_append_replicate,List.length_cons,Nat.succ_mul,Nat.add_comm block]
  simpa using gather (List.range rows) (fun _ h => List.mem_range.mp h)

end HasteBootsExtractedStatement
