namespace HasteBootsExtractedStatement
open Aeneas Aeneas.Std Result
open FormalProof4FHE.HasteBoots
open NativeGoldSolinas (Word add sub mul value)

def scalarWord (w : Word) : Std.U64 := U64.ofNatCore w.val (w.isLt.trans (by decide))

private theorem scalarWord_val (w : Word) : (scalarWord w).val = w.val :=
  U64.ofNatCore_val_eq _

private theorem fieldWord_val (w : Word) : (value w).val = w.val := by
  simp [value,ZMod.val_natCast,Nat.mod_eq_of_lt w.isLt]

def modelPair (a b w : Word) : Std.U64 × Std.U64 :=
  let v := mul b w
  (scalarWord (add a v),scalarWord (sub a v))

/-- Exact canonical output words of the extracted two-reference callback. -/
private theorem callback_words (a b w : Word) :
    statement.solinas_butterfly (scalarWord a) (scalarWord b) (scalarWord w) =
      ok (modelPair a b w) := by
  obtain ⟨plus,minus,run,plusVal,minusVal⟩ := solinas_butterfly_exact
    (scalarWord a) (scalarWord b) (scalarWord w) (by rw [scalarWord_val]; exact a.isLt)
  simp only [scalarWord_val] at plusVal minusVal
  let v := mul b w
  have vVal : v.val = b.val*w.val % NativeFields.goldilocksModulus := by
    rw [← fieldWord_val,NativeGoldSolinas.mul_value,ZMod.val_mul,fieldWord_val,fieldWord_val]
  rw [← vVal] at plusVal minusVal
  have sum : plus = scalarWord (add a v) := by
    apply UScalar.eq_of_val_eq
    rw [scalarWord_val,← fieldWord_val (add a v),NativeGoldSolinas.add_value,ZMod.val_add,
      fieldWord_val,fieldWord_val,plusVal]
  have diff : minus = scalarWord (sub a v) := by
    apply UScalar.eq_of_val_eq
    rw [scalarWord_val,minusVal]
    change _ = NativeGoldSolinas.subRaw a v
    have spec := NativeGoldSolinas.sub_spec a v
    have ha := a.isLt
    have hv := v.isLt
    unfold NativeFields.goldilocksModulus at *
    split at spec <;> omega
  simpa only [sum,diff,modelPair,v] using run

/-- Mutable state of the two halves indexed by lane. Each callback reads
the current pair and replaces exactly those two entries. -/
def writeChunk (twiddle : Std.U64) (initial : ℕ → Std.U64 × Std.U64) :
    ℕ → Result (ℕ → Std.U64 × Std.U64)
  | 0 => ok initial
  | lane+1 => do
    let mem ← writeChunk twiddle initial lane
    let (a,b) := mem lane
    let pair ← statement.solinas_butterfly a b twiddle
    ok (Function.update mem lane pair)

/-- After the paired callbacks have run, every visited lane contains
the model's two output words and every later lane retains both inputs. -/
theorem scalar_chunk_words (a b : ℕ → Word) (w : Word) (count : ℕ) :
    writeChunk (scalarWord w) (fun i => (scalarWord (a i),scalarWord (b i))) count =
      ok (fun i => if i < count then modelPair (a i) (b i) w
        else (scalarWord (a i),scalarWord (b i))) := by
  induction count with
  | zero => simp [writeChunk]
  | succ k ih =>
    simp only [writeChunk,ih,bind_tc_ok,Nat.lt_irrefl,ite_false,callback_words]
    congr 1
    funext i
    by_cases same : i = k
    · subst i
      simp
    · rw [Function.update_of_ne same]
      by_cases prev : i < k <;> simp [prev,show (i < k+1) ↔ i < k by omega]

/-- A completed chunk, read at any lane, agrees word-for-word with the
two flat stage entries used by the existing full-transform theorem. -/
theorem chunk_stage_entries (r start chunk : ℕ) (twid data : List Word) :
    let t := 2^r
    let first := chunk*(2*t)
    let a := fun i => data[first+i]?.getD 0
    let b := fun i => data[first+i+t]?.getD 0
    let w := twid[start+chunk]?.getD 0
    ∃ out, writeChunk (scalarWord w) (fun i => (scalarWord (a i),scalarWord (b i))) t = ok out ∧
      ∀ i, i < t → out i =
        (scalarWord (NativeGoldNttStages.entry r start twid data (first+i)),
         scalarWord (NativeGoldNttStages.entry r start twid data (first+i+t))) := by
  intro t first a b w
  refine ⟨_,scalar_chunk_words a b w t,?_⟩
  intro i inside
  rw [ite_eq_left inside]
  have pos : 0 < t := Nat.two_pow_pos _
  obtain ⟨lc,rc,_,_,_,_⟩ := stage_pair_address (chunk+1) t chunk i (by omega) inside
  have left : first+i = t*(2*chunk)+i := by unfold first; ring
  have right : first+i+t = t*(2*chunk+1)+i := by unfold first; ring
  have idx (j : ℕ) : (t*j+i)/t = j := by rw [Nat.mul_add_div pos,Nat.div_eq_of_lt inside,Nat.add_zero]
  have lane (j : ℕ) : (t*j+i)%t = i := by rw [Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt inside]
  have lowDiv : (first+i)/t = 2*chunk := by rw [left,idx]
  have highDiv : (first+i+t)/t = 2*chunk+1 := by rw [right,idx]
  have lowLane : (first+i)%t = i := by rw [left,lane]
  have highLane : (first+i+t)%t = i := by rw [right,lane]
  change (first+i)/(2*t) = chunk at lc
  change (first+i+t)/(2*t) = chunk at rc
  have even : 2*chunk%2 = 0 := by omega
  have odd : (2*chunk+1)%2 = 1 := by omega
  simp only [NativeGoldNttStages.entry,show 2^r = t from rfl,lc,rc,lowDiv,highDiv,lowLane,
    highLane,even,odd,ite_true,Nat.one_ne_zero,ite_false]
  rfl

/-- Both writes in every complete chunk agree with the actual output
list of a full modeled stage, for any input words and twiddle table. -/
theorem chunk_stage_buffer (log r start chunk : ℕ) (data twid : List Word)
    (inside : (chunk+1)*(2*2^r) ≤ 2^log) :
    let t := 2^r
    let first := chunk*(2*t)
    let input := fun i => (scalarWord (data[first+i]?.getD 0), scalarWord (data[first+i+t]?.getD 0))
    let stage := NativeGoldNtt.stage log r start twid data
    ∃ out, writeChunk (scalarWord (twid[start+chunk]?.getD 0)) input t = ok out ∧
      ∀ i, i < t → out i =
        (scalarWord (stage[first+i]?.getD 0),scalarWord (stage[first+i+t]?.getD 0)) := by
  intro t first input stage
  obtain ⟨out,run,cells⟩ := chunk_stage_entries r start chunk twid data
  refine ⟨out,run,?_⟩
  intro i hi
  have limit : first+2*t ≤ 2^log := by simpa only [Nat.succ_mul,first,t] using inside
  have read (j : ℕ) (hj : j < 2^log) :
      stage[j]?.getD 0 = NativeGoldNttStages.entry r start twid data j := by
    have len := NativeGoldNtt.stage_length log r start twid data
    rw [List.getElem?_eq_getElem (show j < stage.length by change j < (NativeGoldNtt.stage _ _ _ _ _).length; omega),
      Option.getD_some]
    exact NativeGoldNttStages.stage_get log r start twid data ⟨j,hj⟩
  rw [read _ (by omega),read _ (by omega)]
  exact cells i hi


/-- Apply consecutive complete chunks to a flat word buffer. -/
def writeChunks (t : ℕ) (weight : ℕ → Std.U64) (input : ℕ → Std.U64) :
    ℕ → Result (ℕ → Std.U64)
  | 0 => ok input
  | k+1 => do
    let mem ← writeChunks t weight input k
    let first := k*(2*t)
    let pairs ← writeChunk (weight k) (fun i => (mem (first+i), mem (first+i+t))) t
    return fun j => if first ≤ j ∧ j < first+2*t then
      if j-first < t then (pairs (j-first)).1 else (pairs (j-first-t)).2
      else mem j

theorem chunk_prefix_buffer (log r start count : ℕ) (data twid : List Word)
    (inside : count*(2*2^r) ≤ 2^log) :
    let t := 2^r
    let input := fun j : ℕ => scalarWord (data[j]?.getD 0)
    let output := fun j : ℕ => scalarWord ((NativeGoldNtt.stage log r start twid data)[j]?.getD 0)
    writeChunks t (fun k => scalarWord (twid[start+k]?.getD 0)) input count =
      ok (fun j => if j < count*(2*t) then output j else input j) := by
  intro t input output
  induction count with
  | zero => simp [writeChunks]
  | succ k ih =>
    let first := k*(2*t)
    have bound : first+2*t ≤ 2^log := by simpa only [Nat.succ_mul,first,t] using inside
    have prev := ih (show k*(2*2^r) ≤ 2^log by change first ≤ _; omega)
    obtain ⟨pairs,run,cells⟩ := chunk_stage_buffer log r start k data twid inside
    simp only [writeChunks,prev,bind_tc_ok]
    change (do
      let pairs ← writeChunk _ (fun i =>
        (if first+i < first then output (first+i) else input (first+i),
         if first+i+t < first then output (first+i+t) else input (first+i+t))) t
      pure _) = _
    simp only [show ∀ i, ¬first+i < first by intro i; omega,
      show ∀ i, ¬first+i+t < first by intro i; omega,ite_false]
    rw [show writeChunk (scalarWord (twid[start+k]?.getD 0))
      (fun i => (input (first+i),input (first+i+t))) t = ok pairs from run]
    simp only [bind_tc_ok,pure]
    congr 1
    funext j
    rw [Nat.succ_mul k (2*t)]
    change (if first ≤ j ∧ j < first+2*t then (if j-first < t then (pairs (j-first)).1 else (pairs (j-first-t)).2) else (if j < first then output j else input j)) =
      if j < first+2*t then output j else input j
    by_cases low : j < first
    · simp [show ¬first ≤ j by omega,low,show j < first+2*t by omega]
    by_cases high : j < first+2*t
    · simp only [show first ≤ j by omega,high,and_self,ite_true]
      by_cases left : j-first < t
      · simp only [left,ite_true]
        have h := congrArg Prod.fst (cells (j-first) left)
        change (pairs (j-first)).1 = output (first+(j-first)) at h
        simpa only [show first+(j-first) = j by omega] using h
      · simp only [left,ite_false]
        have h := congrArg Prod.snd (cells (j-first-t) (by change j-first-t < t; omega))
        change (pairs (j-first-t)).2 = output (first+(j-first-t)+t) at h
        simpa only [show first+(j-first-t)+t = j by omega] using h
    · simp [high,low]


/-- Execute successive scalar stages, passing each completed buffer directly
to the next stage. Reads beyond a stage's allocation have the model's default. -/
def writeBreadth (log depth half : ℕ) (weight : ℕ → Std.U64) :
    ℕ → (ℕ → Std.U64) → Result (ℕ → Std.U64)
  | 0, mem => ok mem
  | r+1, mem => do
    let groups := 2^(log-(r+1))
    let start := groups*2^depth+half*groups
    let next ← writeChunks (2^r) (fun k => weight (start+k)) mem groups
    writeBreadth log depth half weight r (fun j => if j < 2^log then next j else scalarWord 0)

/-- The extracted butterfly callbacks compose across all breadth-first stages. -/
theorem scalar_breadth_buffer (log depth half remaining : ℕ) (twid data : List Word)
    (fits : remaining ≤ log) :
    writeBreadth log depth half (fun j => scalarWord (twid[j]?.getD 0)) remaining
      (fun j => scalarWord (data[j]?.getD 0)) =
      ok (fun j => scalarWord ((NativeGoldNtt.breadth log depth half twid remaining data)[j]?.getD 0)) := by
  induction remaining generalizing data with
  | zero => rfl
  | succ r ih =>
    let groups := 2^(log-(r+1))
    let start := groups*2^depth+half*groups
    let stage := NativeGoldNtt.stage log r start twid data
    have cover : groups*(2*2^r) = 2^log := by
      unfold groups
      rw [Nat.mul_comm 2 (2^r), ← pow_succ, ← pow_add]
      congr 1
      omega
    have run := chunk_prefix_buffer log r start groups data twid cover.le
    unfold writeBreadth
    dsimp only
    rw [run,bind_tc_ok]
    have mem : (fun j : ℕ => if j < 2^log then
        (if j < groups*(2*2^r) then scalarWord (stage[j]?.getD 0) else scalarWord (data[j]?.getD 0))
        else scalarWord 0) = (fun j => scalarWord (stage[j]?.getD 0)) := by
      funext j
      rw [cover]
      by_cases h : j < 2^log
      · simp [h]
      · have outside : stage.length ≤ j := by
          change (NativeGoldNtt.stage _ _ _ _ _).length ≤ j
          rw [NativeGoldNtt.stage_length]
          omega
        simp [h,List.getElem?_eq_none outside]
    rw [mem]
    exact ih stage (by omega)


def PackedStage.exponent : PackedStage → Nat
  | .avx2Half1 | .avx512Half1 => 0
  | .avx2Half2 | .avx512Half2 => 1
  | .avx512Half4 => 2

/-- Each packed execution reads canonical words from the input and twiddle
lists and returns precisely the word in the full reference stage buffer. -/
theorem packed_stage_buffer (stage : PackedStage) (log start : Nat) (twid data : List Word)
    (j : Fin (2^log)) :
    packedStageOutput stage (fun i => scalarWord (data[i]?.getD 0))
      (fun i => scalarWord (twid[i]?.getD 0)) start j.val =
      ok (scalarWord ((NativeGoldNtt.stage log stage.exponent start twid data)[j.val]?.getD 0)) := by
  let half := stage.layout.2.1
  have width : 2^stage.exponent = half := by cases stage <;> rfl
  have side : j.val%(2*half) < half ↔ j.val/half%2 = 0 := by
    cases stage <;> simp only [half,PackedStage.layout] <;> omega
  obtain ⟨pair,scalar,out⟩ := packed_stage_word stage (fun i => scalarWord (data[i]?.getD 0))
    (fun i => scalarWord (twid[i]?.getD 0)) (fun i => by rw [scalarWord_val]; exact Fin.isLt _) start j.val
  rw [callback_words] at scalar
  cases scalar
  rw [out,List.getElem?_eq_getElem (l := NativeGoldNtt.stage log stage.exponent start twid data) (by rw [NativeGoldNtt.stage_length]; exact j.isLt),Option.getD_some,
    NativeGoldNttStages.stage_get log stage.exponent start twid data j]
  simp only [NativeGoldNttStages.entry,width,modelPair]
  change (ok (if j.val%(2*half) < half then _ else _)) = ok (scalarWord (if j.val/half%2 = 0 then _ else _))
  by_cases left : j.val%(2*half) < half
  · simp only [left,side.mp left,ite_true]
    rfl
  · simp only [left,mt side.mpr left,ite_false]
    rfl


/-- During an in-place packed stage, earlier blocks may already contain
their outputs. Agreement on the currently borrowed block and its twiddle
group suffices for the reference result at every physical output slot. -/
theorem packed_borrowed_output (stage : PackedStage) (log start block : Nat)
    (twid data : List Word) (borrowed group : Nat → Std.U64) :
    let lanes := stage.layout.1
    let width := 2*lanes
    let weights := lanes/stage.layout.2.1
    (∀ i < width, borrowed i = scalarWord (data[block*width+i]?.getD 0)) →
    (∀ i < weights, group i = scalarWord (twid[start+block*weights+i]?.getD 0)) →
    ∀ j : Fin width, block*width+j.val < 2^log →
      packedOutput stage borrowed group j.val =
        ok (scalarWord ((NativeGoldNtt.stage log stage.exponent start twid data)[block*width+j.val]?.getD 0)) := by
  intro lanes width weights same groupEq j inside
  have pos : 0 < width := by cases stage <;> decide
  have localEq := packed_output_local stage borrowed _ group _ j same groupEq
  rw [localEq]
  have full := packed_stage_buffer stage log start twid data ⟨_,inside⟩
  have div : (block*width+j.val)/width = block := by
    rw [Nat.mul_comm block width,Nat.mul_add_div pos,Nat.div_eq_of_lt j.isLt,Nat.add_zero]
  have rem : (block*width+j.val)%width = j.val := by
    rw [Nat.mul_comm block width,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt j.isLt]
  simpa only [packedStageOutput,show 2*stage.layout.1 = width from rfl,div,rem] using full

private def collectWords (read : Nat → Result Std.U64) : Nat → Result (Nat → Std.U64)
  | 0 => ok (fun _ => scalarWord 0)
  | n+1 => do
    let prior ← collectWords read n
    let word ← read n
    ok (Function.update prior n word)

private theorem collectWords_exact (read : Nat → Result Std.U64) (expected : Nat → Std.U64)
    (n : Nat) (cells : ∀ j, j < n → read j = ok (expected j)) :
    collectWords read n = ok (fun j => if j < n then expected j else scalarWord 0) := by
  induction n with
  | zero => simp [collectWords]
  | succ n ih =>
    rw [collectWords,ih (fun j h => cells j (by omega)),bind_tc_ok,cells n (by omega),bind_tc_ok]
    congr 1
    funext j
    by_cases same : j = n
    · subst j
      simp
    · rw [Function.update_of_ne same]
      by_cases before : j < n <;> simp [before,show (j < n+1) ↔ j < n by omega]

private def writePackedPair (stage : PackedStage) (start : Nat) (weight : Nat → Std.U64)
    (prior : Result (Nat → Std.U64)) (pair : Nat × Nat) : Result (Nat → Std.U64) := do
  let mem ← prior
  let width := 2*stage.layout.1
  let base := pair.1*width
  let block ← collectWords (packedOutput stage (fun i => mem (base+i))
    (fun i => weight (start+pair.2*(stage.layout.1/stage.layout.2.1)+i))) width
  ok (fun j => if base ≤ j ∧ j < base+width then block (j-base) else mem j)

/-- Execute consecutive packed block assignments in place, taking both
input vectors from the buffer left by the preceding assignment. -/
def packedBlockWrites (stage : PackedStage) (start : Nat) (weight initial : Nat → Std.U64) :
    Nat → Result (Nat → Std.U64)
  | 0 => ok initial
  | b+1 => writePackedPair stage start weight (packedBlockWrites stage start weight initial b) (b,b)

/-- After every complete block assignment the visited prefix is the
reference stage output and all other addresses retain their initial words. -/
theorem packed_block_writes (stage : PackedStage) (log start : Nat) (twid data : List Word)
    (b : Nat) (fits : b*(2*stage.layout.1) ≤ 2^log) :
    packedBlockWrites stage start (fun i => scalarWord (twid[i]?.getD 0))
      (fun i => scalarWord (data[i]?.getD 0)) b =
      ok (fun j => if j < b*(2*stage.layout.1) then
        scalarWord ((NativeGoldNtt.stage log stage.exponent start twid data)[j]?.getD 0)
        else scalarWord (data[j]?.getD 0)) := by
  let width := 2*stage.layout.1
  let out := fun j : Nat => scalarWord ((NativeGoldNtt.stage log stage.exponent start twid data)[j]?.getD 0)
  induction b with
  | zero => simp [packedBlockWrites]
  | succ b ih =>
    let base := b*width
    have endBound : base+width ≤ 2^log := by
      change (b+1)*width ≤ 2^log at fits
      rwa [Nat.succ_mul] at fits
    let mem := fun j : Nat => if j < base then out j else scalarWord (data[j]?.getD 0)
    have prior := ih (show b*(2*stage.layout.1) ≤ 2^log from (Nat.le_add_right base width).trans endBound)
    change _ = ok mem at prior
    let group := fun i : Nat => scalarWord (twid[start+b*(stage.layout.1/stage.layout.2.1)+i]?.getD 0)
    have cells := collectWords_exact (packedOutput stage (fun i => mem (base+i)) group)
      (fun i => out (base+i)) width (by
        intro j hj
        refine packed_borrowed_output stage log start b twid data _ _ ?_ ?_ ⟨j,hj⟩ ?_
        · intro i _
          simp [mem,base,width]
        · intro i _
          rfl
        · change base+j < 2^log
          omega)
    rw [packedBlockWrites,writePackedPair,prior,bind_tc_ok]
    dsimp only
    rw [cells,bind_tc_ok]
    congr 1
    funext j
    change (if base ≤ j ∧ j < base+width then
      (if j-base < width then out (base+(j-base)) else scalarWord 0) else mem j) =
      (if j < (b+1)*width then out j else scalarWord (data[j]?.getD 0))
    rw [Nat.succ_mul]
    by_cases before : j < base
    · simp [mem,before,show ¬base ≤ j by omega,show j < b*width+width by change j < base+width; omega]
    · by_cases inside : j < base+width
      · simp [show base ≤ j by omega,inside,show j-base < width by omega,
          Nat.add_sub_of_le (show base ≤ j by omega),show j < b*width+width from inside]
      · simp [mem,before,inside,show ¬j < b*width+width from inside]

/-- Fold writes over the paired data and twiddle indices, using the two
actual slice lengths to determine where zip terminates. -/
def packedZipWrites (stage : PackedStage) (start n twiddleLen : Nat)
    (weight initial : Nat → Std.U64) : Result (Nat → Std.U64) :=
  let lanes := stage.layout.1
  let visits := (List.range (n/lanes/2)).zip
    (List.range ((twiddleLen-start)/(lanes/stage.layout.2.1)))
  visits.foldl (writePackedPair stage start weight) (ok initial)

theorem packed_zip_writes_buffer (stage : PackedStage) (log blocks : Nat) (twid data : List Word)
    (size : blocks*(2*stage.layout.1) = 2^log)
    (dataSize : data.length = 2^log) (tableSize : twid.length = 2^log) :
    let start := data.length/(2*stage.layout.2.1)
    packedZipWrites stage start data.length twid.length (fun j => scalarWord (twid[j]?.getD 0))
      (fun j => scalarWord (data[j]?.getD 0)) =
      ok (fun j => scalarWord ((NativeGoldNtt.stage log stage.exponent start twid data)[j]?.getD 0)) := by
  intro start
  let n := blocks*(2*stage.layout.1)
  let lanes := stage.layout.1
  let half := stage.layout.2.1
  let visits := (List.range (n/lanes/2)).zip (List.range ((n-n/(2*half))/(lanes/half)))
  obtain ⟨len,paired,_⟩ := packed_zip_coverage stage blocks
  change visits.length = blocks at len
  have diag : visits = (List.range blocks).map (fun j => (j,j)) := by
    apply List.ext_getElem (by simpa using len)
    intro j hj _
    have h := paired ⟨j,len ▸ hj⟩
    change visits[j]? = some (j,j) at h
    simpa [List.getElem?_eq_getElem hj] using h
  let weight := fun j : Nat => scalarWord (twid[j]?.getD 0)
  let initial := fun j : Nat => scalarWord (data[j]?.getD 0)
  have fold : ∀ b, ((List.range b).map (fun j => (j,j))).foldl
      (writePackedPair stage start weight) (ok initial) = packedBlockWrites stage start weight initial b := by
    intro b
    induction b with
    | zero => rfl
    | succ b ih => simp only [List.range_succ,List.map_append,List.map_cons,List.map_nil,
        List.foldl_append,List.foldl_cons,List.foldl_nil,ih,packedBlockWrites]
  have lengths : data.length = n := dataSize.trans size.symm
  have tables : twid.length = n := tableSize.trans size.symm
  have cursor : start = n/(2*half) := congrArg (fun k => k/(2*half)) lengths
  unfold packedZipWrites
  change ((List.range (data.length/lanes/2)).zip (List.range ((twid.length-start)/(lanes/half)))).foldl
    (writePackedPair stage start weight) (ok initial) = _
  have visitEq : (List.range (data.length/lanes/2)).zip (List.range ((twid.length-start)/(lanes/half))) = visits := by rw [lengths,tables,cursor]
  rw [visitEq]
  rw [diag,fold,packed_block_writes stage log start twid data blocks size.le,size]
  congr 1
  funext j
  by_cases h : j < 2^log
  · simp [h]
  · simp [h,List.getElem?_eq_none (show data.length ≤ j by omega),
      List.getElem?_eq_none (show (NativeGoldNtt.stage log stage.exponent start twid data).length ≤ j by
        rw [NativeGoldNtt.stage_length]; omega)]

/-- Pass the collected output of each packed stage to the following one. -/
def packedSequence (log : Nat) (weight : Nat → Std.U64) :
    List (PackedStage × Nat) → (Nat → Std.U64) → Result (Nat → Std.U64)
  | [],mem => ok mem
  | (stage,start)::rest,mem => do
    let next ← collectWords (packedStageOutput stage mem weight start) (2^log)
    packedSequence log weight rest next

theorem packed_sequence_buffer (log : Nat) (schedule : List (PackedStage × Nat)) (twid data : List Word) :
    packedSequence log (fun j => scalarWord (twid[j]?.getD 0)) schedule
      (fun j => scalarWord (data[j]?.getD 0)) =
    ok (fun j => scalarWord ((schedule.foldl (fun mem p =>
      NativeGoldNtt.stage log p.1.exponent p.2 twid mem) data)[j]?.getD 0)) := by
  induction schedule generalizing data with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨stage,start⟩ := p
    let next := NativeGoldNtt.stage log stage.exponent start twid data
    have collected := collectWords_exact _ (fun j => scalarWord (next[j]?.getD 0)) (2^log)
      (fun j h => packed_stage_buffer stage log start twid data ⟨j,h⟩)
    have mem : (fun j => if j < 2^log then scalarWord (next[j]?.getD 0) else scalarWord 0) =
        (fun j => scalarWord (next[j]?.getD 0)) := by
      funext j
      by_cases inside : j < 2^log
      · simp [inside]
      · have outside : next.length ≤ j := by
          rw [show next.length = 2^log from NativeGoldNtt.stage_length _ _ _ _ _]
          omega
        simp [inside,List.getElem?_eq_none outside]
    rw [packedSequence,collected,bind_tc_ok,mem]
    exact ih next

/-- Run a packed schedule with each zipped loop reading the buffer produced
by the preceding stage. Both native views have the transform length. -/
def packedZipSequence (n : Nat) (weight : Nat → Std.U64) :
    List (PackedStage × Nat) → (Nat → Std.U64) → Result (Nat → Std.U64)
  | [],mem => ok mem
  | (stage,start)::rest,mem => do
    let next ← packedZipWrites stage start n n weight mem
    packedZipSequence n weight rest next

/-- If each cursor addresses the stage's twiddle suffix and every data block
is complete, sequential zipped assignments implement the full schedule. -/
theorem packed_zip_sequence_buffer (log : Nat) (schedule : List (PackedStage × Nat))
    (twid data : List Word) (tableSize : twid.length = 2^log) (dataSize : data.length = 2^log)
    (valid : ∀ p ∈ schedule, p.2 = 2^log/(2*p.1.layout.2.1) ∧
      ∃ blocks, blocks*(2*p.1.layout.1) = 2^log) :
    packedZipSequence (2^log) (fun j => scalarWord (twid[j]?.getD 0)) schedule
      (fun j => scalarWord (data[j]?.getD 0)) =
    ok (fun j => scalarWord ((schedule.foldl (fun mem p =>
      NativeGoldNtt.stage log p.1.exponent p.2 twid mem) data)[j]?.getD 0)) := by
  induction schedule generalizing data with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨stage,start⟩ := p
    obtain ⟨cursor,blocks,whole⟩ := valid (stage,start) List.mem_cons_self
    have run := packed_zip_writes_buffer stage log blocks twid data whole dataSize tableSize
    change start = 2^log/(2*stage.layout.2.1) at cursor
    simp only [dataSize,tableSize,← cursor] at run
    rw [packedZipSequence,run,bind_tc_ok]
    exact ih _ (NativeGoldNtt.stage_length _ _ _ _ _) (fun p h => valid p (List.mem_cons_of_mem _ h))

/-- Execute the two or three packed stages using the cursor projection
extracted from the native straight-line suffix. -/
def packedTailWith (eight : Bool) (start : Std.Usize)
    (run : List (PackedStage × Nat) → (Nat → Std.U64) → Result (Nat → Std.U64))
    (mem : Nat → Std.U64) : Result (Nat → Std.U64) := do
  if eight then
    let (a,b,c) ← statement.packed_offsets8 start
    run [(.avx512Half4,a.val),(.avx512Half2,b.val),(.avx512Half1,c.val)] mem
  else
    let (a,b) ← statement.packed_offsets4 start
    run [(.avx2Half2,a.val),(.avx2Half1,b.val)] mem

def packedNativeTail (eight : Bool) (log : Nat) (start : Std.Usize)
    (weight mem : Nat → Std.U64) :=
  packedTailWith eight start (packedSequence log weight) mem

/-- At the top-level wide-loop exit, the two native packed schedules
compute the corresponding suffix of the breadth-first reference transform. -/
theorem packed_native_tails (eight : Bool) (k : Nat) (start : Std.Usize)
    (initial : start.val = 2^k) (fits : start.val*4 ≤ Usize.max)
    (twid data : List Word) :
    let remaining := if eight then 3 else 2
    let log := k+remaining
    packedNativeTail eight log start (fun j => scalarWord (twid[j]?.getD 0))
      (fun j => scalarWord (data[j]?.getD 0)) =
      ok (fun j => scalarWord ((NativeGoldNtt.breadth log 0 0 twid remaining data)[j]?.getD 0)) := by
  obtain ⟨b,mul,bVal⟩ := WP.spec_imp_exists (Usize.mul_spec (x := start) (y := 2#usize) (by scalar_tac))
  change b.val = start.val*2 at bVal
  cases eight with
  | false =>
    simp [packedNativeTail,packedTailWith,statement.packed_offsets4,mul,packed_sequence_buffer,
      NativeGoldNtt.breadth,PackedStage.exponent,bVal,initial,pow_succ]
  | true =>
    obtain ⟨c,mul2,cVal⟩ := WP.spec_imp_exists (Usize.mul_spec (x := b) (y := 2#usize) (by scalar_tac))
    change c.val = b.val*2 at cVal
    simp [packedNativeTail,packedTailWith,statement.packed_offsets8,mul,mul2,packed_sequence_buffer,
      NativeGoldNtt.breadth,PackedStage.exponent,cVal,bVal,initial,pow_succ]


/-- At calibrated sizes containing a full pair of SIMD vectors, the
extracted cursor updates drive complete zipped block writes at every stage. -/
theorem packed_zip_native_tails (eight : Bool) (k : Nat) (start : Std.Usize)
    (initial : start.val = 2^(k+1)) (fits : start.val*4 ≤ Usize.max) (twid data : List Word) :
    let remaining := if eight then 3 else 2
    let log := k+1+remaining
    twid.length = 2^log → data.length = 2^log →
    packedTailWith eight start (packedZipSequence (2^log) (fun j => scalarWord (twid[j]?.getD 0)))
      (fun j => scalarWord (data[j]?.getD 0)) =
      ok (fun j => scalarWord ((NativeGoldNtt.breadth log 0 0 twid remaining data)[j]?.getD 0)) := by
  intro remaining log tableSize dataSize
  obtain ⟨b,mul,bVal⟩ := WP.spec_imp_exists (Usize.mul_spec (x := start) (y := 2#usize) (by scalar_tac))
  change b.val = start.val*2 at bVal
  have seq := packed_zip_sequence_buffer log
  cases eight with
  | false =>
    let sched : List (PackedStage × Nat) := [(.avx2Half2,start.val),(.avx2Half1,b.val)]
    have run := seq sched twid data tableSize dataSize (by
      intro p hp
      simp only [sched,List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl | rfl <;> constructor
      all_goals first | exact ⟨2^k,by simp [log,remaining,PackedStage.layout,pow_succ]; all_goals omega⟩
                      | simp [log,remaining,PackedStage.layout,pow_succ,bVal,initial]; all_goals omega)
    simp only [packedTailWith,statement.packed_offsets4,mul,bind_tc_ok]
    rw [run]
    simp [sched,log,remaining,NativeGoldNtt.breadth,PackedStage.exponent,bVal,initial,pow_succ]
  | true =>
    obtain ⟨c,mul2,cVal⟩ := WP.spec_imp_exists (Usize.mul_spec (x := b) (y := 2#usize) (by scalar_tac))
    change c.val = b.val*2 at cVal
    let sched : List (PackedStage × Nat) := [(.avx512Half4,start.val),(.avx512Half2,b.val),(.avx512Half1,c.val)]
    have run := seq sched twid data tableSize dataSize (by
      intro p hp
      simp only [sched,List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl | rfl | rfl <;> constructor
      all_goals first | exact ⟨2^k,by simp [log,remaining,PackedStage.layout,pow_succ]; all_goals omega⟩
                      | simp [log,remaining,PackedStage.layout,pow_succ,cVal,bVal,initial]; all_goals omega)
    simp only [packedTailWith,statement.packed_offsets8,mul,mul2,bind_tc_ok]
    rw [run]
    simp [sched,log,remaining,NativeGoldNtt.breadth,PackedStage.exponent,cVal,bVal,initial,pow_succ]

/-- Read a word from the contiguous-vector loop's output. Both halves use
the same vector index and lane, and the chunk supplies one broadcast twiddle. -/
def wideOutput (eight : Bool) (half start : Nat) (data weight : Nat → Std.U64) (j : Nat) :
    Result Std.U64 := do
  let lanes := if eight then 8 else 4
  let group := j/(2*half)
  let i := j%half
  let first := group*(2*half)+(i/lanes*lanes+i%lanes)
  let a := data first
  let b := data (first+half)
  let w := weight (start+group)
  let pair ← if eight then statement.lane_butterfly8 a b w else statement.lane_butterfly4 a b w
  ok (if j/half%2 = 0 then pair.1 else pair.2)

private theorem vector_pair_words (eight : Bool) (a b w : Word) :
    (if eight then statement.lane_butterfly8 (scalarWord a) (scalarWord b) (scalarWord w)
     else statement.lane_butterfly4 (scalarWord a) (scalarWord b) (scalarWord w)) =
      ok (modelPair a b w) := by
  have canon : (scalarWord a).val < NativeFields.goldilocksModulus := by rw [scalarWord_val]; exact a.isLt
  obtain ⟨u,v,four,eightRun,uv,vv⟩ := simd_lane_butterfly_exact _ (scalarWord b) (scalarWord w) canon
  obtain ⟨x,y,scalar,xv,yv⟩ := solinas_butterfly_exact _ (scalarWord b) (scalarWord w) canon
  have ux : u = x := UScalar.eq_of_val_eq (uv.trans xv.symm)
  have vy : v = y := UScalar.eq_of_val_eq (vv.trans yv.symm)
  rw [callback_words] at scalar
  cases eight <;> simp only [Bool.false_eq_true,ite_false,ite_true,four,eightRun,ux,vy] <;> exact scalar.symm

theorem wide_stage_buffer (eight : Bool) (log r start : Nat) (twid data : List Word) (j : Fin (2^log)) :
    wideOutput eight (2^r) start (fun i => scalarWord (data[i]?.getD 0))
      (fun i => scalarWord (twid[i]?.getD 0)) j.val =
      ok (scalarWord ((NativeGoldNtt.stage log r start twid data)[j.val]?.getD 0)) := by
  rw [List.getElem?_eq_getElem (l := NativeGoldNtt.stage log r start twid data)
    (by rw [NativeGoldNtt.stage_length]; exact j.isLt),Option.getD_some,
    NativeGoldNttStages.stage_get log r start twid data j]
  unfold wideOutput
  simp only [Nat.div_add_mod']
  cases eight <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;>
    first
    | rw [show ∀ a b w, statement.lane_butterfly4 (scalarWord a) (scalarWord b) (scalarWord w) = _
        from vector_pair_words false,bind_tc_ok]
    | rw [show ∀ a b w, statement.lane_butterfly8 (scalarWord a) (scalarWord b) (scalarWord w) = _
        from vector_pair_words true,bind_tc_ok]
  all_goals
    unfold NativeGoldNttStages.entry
    by_cases side : j.val / 2^r % 2 = 0 <;> simp [side,modelPair]

/-- Execute each wide stage using the completed buffer from the previous one. -/
def widePrefix (eight : Bool) (log tail : Nat) (weight : Nat → Std.U64) :
    Nat → (Nat → Std.U64) → Result (Nat → Std.U64)
  | 0,mem => ok mem
  | k+1,mem => do
    let r := tail+k
    let next ← collectWords (wideOutput eight (2^r) (2^(log-(r+1))) mem weight) (2^log)
    widePrefix eight log tail weight k next

def wideReference (log tail : Nat) (twid : List Word) : Nat → List Word → List Word
  | 0,data => data
  | k+1,data => wideReference log tail twid k
      (NativeGoldNtt.stage log (tail+k) (2^(log-(tail+k+1))) twid data)

theorem wide_prefix_buffer (eight : Bool) (log tail k : Nat) (twid data : List Word) :
    widePrefix eight log tail (fun j => scalarWord (twid[j]?.getD 0)) k
      (fun j => scalarWord (data[j]?.getD 0)) =
      ok (fun j => scalarWord ((wideReference log tail twid k data)[j]?.getD 0)) := by
  induction k generalizing data with
  | zero => rfl
  | succ k ih =>
    let r := tail+k
    let start := 2^(log-(r+1))
    let next := NativeGoldNtt.stage log r start twid data
    have collected := collectWords_exact _ (fun j => scalarWord (next[j]?.getD 0)) (2^log)
      (fun j h => wide_stage_buffer eight log r start twid data ⟨j,h⟩)
    have mem : (fun j => if j < 2^log then scalarWord (next[j]?.getD 0) else scalarWord 0) =
        (fun j => scalarWord (next[j]?.getD 0)) := by
      funext j
      by_cases inside : j < 2^log
      · simp [inside]
      · have outside : next.length ≤ j := by rw [show next.length = 2^log from NativeGoldNtt.stage_length _ _ _ _ _]; omega
        simp [inside,List.getElem?_eq_none outside]
    unfold widePrefix
    dsimp only
    rw [collected,bind_tc_ok,mem]
    exact ih next


private theorem breadth_after_wide (log tail k : Nat) (twid data : List Word) :
    NativeGoldNtt.breadth log 0 0 twid tail (wideReference log tail twid k data) =
      NativeGoldNtt.breadth log 0 0 twid (tail+k) data := by
  induction k generalizing data with
  | zero => rfl
  | succ k ih =>
    rw [wideReference,ih]
    change _ = NativeGoldNtt.breadth log 0 0 twid ((tail+k)+1) data
    conv_rhs => unfold NativeGoldNtt.breadth
    simp

/-- Feed the wide prefix directly into the native packed suffix, taking the
twiddle cursor from the checked wide-loop counter execution. -/
def simdBreadth (eight : Bool) (log k : Nat) (n t m w : Std.Usize)
    (weight mem : Nat → Std.U64) : Result (Nat → Std.U64) := do
  let (_,_,start) ← wideExit eight n k t m w
  let buffer ← widePrefix eight log (if eight then 3 else 2) weight k mem
  packedNativeTail eight log start weight buffer

theorem simd_breadth_buffer (eight : Bool) (k : Nat) (n t m w : Std.Usize)
    (groups : m.val = 1) (offset : w.val = 1) (twid data : List Word) :
    let lanes : Nat := if eight then 8 else 4
    let tail : Nat := if eight then 3 else 2
    let log := k+tail
    n.val = 2^k*lanes → t.val = 2^k*(lanes/2) →
    simdBreadth eight log k n t m w (fun j => scalarWord (twid[j]?.getD 0))
      (fun j => scalarWord (data[j]?.getD 0)) =
      ok (fun j => scalarWord ((NativeGoldNtt.breadth log 0 0 twid log data)[j]?.getD 0)) := by
  intro lanes tail log size half
  obtain ⟨te,me,we,run,_,_,cursor⟩ := wide_exit_exact eight n k t m w (by omega) (by omega)
    (by simpa only [groups,Nat.one_mul] using size) half
  rw [groups,Nat.one_mul] at cursor
  have fits : we.val*4 ≤ Usize.max := by
    have hn : n.val ≤ Usize.max := by scalar_tac
    have minWidth : 4 ≤ lanes := by cases eight <;> decide
    rw [cursor]
    exact (Nat.mul_le_mul_left _ minWidth).trans (size ▸ hn)
  simp only [simdBreadth,run,bind_tc_ok,wide_prefix_buffer]
  rw [packed_native_tails eight k we cursor fits twid (wideReference log tail twid k data)]
  change ok (fun j : Nat => scalarWord ((NativeGoldNtt.breadth log 0 0 twid tail
    (wideReference log tail twid k data))[j]?.getD 0)) = _
  rw [breadth_after_wide,Nat.add_comm tail k]

/-- Initialize both SIMD widths from the extracted counters and execute
the complete transform at heights within the recursion cutoff. -/
theorem calibrated_simd_transform (eight : Bool) (k : Nat) (n : Std.Usize)
    (twid data : List Word) :
    let tail : Nat := if eight then 3 else 2
    let log := k + tail
    n.val = 2^log → log ≤ 10 →
    ∃ t, statement.scalar_start n = ok (true,t,1#usize,1#usize) ∧
      simdBreadth eight log k n t (1#usize) (1#usize)
        (fun j => scalarWord (twid[j]?.getD 0)) (fun j => scalarWord (data[j]?.getD 0)) =
        ok (fun j => scalarWord ((NativeGoldNtt.depthFirst log 0 0 twid data)[j]?.getD 0)) := by
  intro tail log size cutoff
  have fits : n.val ≤ 1024 := size ▸ Nat.pow_le_pow_right (by decide : 0 < 2) cutoff
  obtain ⟨t,start,half⟩ := calibrated_start n fits
  refine ⟨t,start,?_⟩
  have breadth : ∀ h ≤ 10, NativeGoldNtt.depthFirst h 0 0 twid data =
      NativeGoldNtt.breadth h 0 0 twid h data := by
    intro h small
    cases h with
    | zero => rfl
    | succ l => simp [NativeGoldNtt.depthFirst,small]
  rw [breadth log cutoff]
  apply simd_breadth_buffer eight k n t _ _ rfl rfl
  · rw [size,Nat.pow_add]
    cases eight <;> rfl
  · rw [half,size,Nat.pow_add]
    cases eight <;> dsimp [tail] <;> omega

open NativeFieldRepresentation NativeFields

/-- Every in-range SIMD output word represents evaluation of the original
coefficient polynomial at the corresponding native odd-root node. -/
theorem calibrated_simd_evaluation_words (eight : Bool) (k : Nat) (n : Std.Usize)
    (root : Word) (data : List GoldWord) :
    let log := k + (if eight then 3 else 2)
    n.val = 2^log → log ≤ 10 → data.length = 2^log →
    IsPrimitiveRoot (value root) (2^(log+1)) →
    ∃ t buffer, statement.scalar_start n = ok (true,t,1#usize,1#usize) ∧
      simdBreadth eight log k n t (1#usize) (1#usize)
        (fun j => scalarWord ((NativeGoldNtt.twiddles log root)[j]?.getD 0))
        (fun j => scalarWord ((data.map NativeGoldSolinas.canonical)[j]?.getD 0)) = ok buffer ∧
      (∀ j, (buffer j).val < goldilocksModulus) ∧
      ∀ i : Fin (2^log), ((buffer i.val).val : Goldilocks) =
        NTTRowCheck.evaluation (NTTButterfly.nodes log (value root))
          (fun j => goldValue (data[j.val]?.getD 0)) i := by
  intro log size cutoff length primitive
  obtain ⟨t,start,run⟩ := calibrated_simd_transform eight k n
    (NativeGoldNtt.twiddles log root) (data.map NativeGoldSolinas.canonical) size cutoff
  refine ⟨t,_,start,run,fun j => ?_,?_⟩
  · rw [scalarWord_val]
    exact Fin.isLt _
  intro i
  let output := NativeGoldNtt.depthFirst log 0 0 (NativeGoldNtt.twiddles log root)
    (data.map NativeGoldSolinas.canonical)
  have inside : i.val < output.length := by
    rw [NativeGoldNtt.depthFirst_length _ _ _ _ _ (by simpa using length)]
    exact i.isLt
  have eqn := congrArg (fun xs : List Goldilocks => xs[i.val]?)
    (NativeGoldNttMeaning.forwardData_evaluation log root data length primitive)
  change ((scalarWord (output[i.val]?.getD 0)).val : Goldilocks) = _
  change ((output.map NativeGoldSolinas.raw).map goldValue)[i.val]? = _ at eqn
  simpa only [List.getElem?_map,List.getElem?_eq_getElem inside,List.getElem?_ofFn,
    dite_eq_left i.isLt,Option.map_some,Option.some.injEq,Option.getD_some,scalarWord_val,
    goldValue,NativeGoldSolinas.raw] using eqn

theorem calibrated_simd_evaluation (eight : Bool) (k : Nat) (n : Std.Usize)
    (root : Word) (data : List GoldWord) :
    let log := k + (if eight then 3 else 2)
    n.val = 2^log → log ≤ 10 → data.length = 2^log →
    IsPrimitiveRoot (value root) (2^(log+1)) →
    ∃ t buffer, statement.scalar_start n = ok (true,t,1#usize,1#usize) ∧
      simdBreadth eight log k n t (1#usize) (1#usize)
        (fun j => scalarWord ((NativeGoldNtt.twiddles log root)[j]?.getD 0))
        (fun j => scalarWord ((data.map NativeGoldSolinas.canonical)[j]?.getD 0)) = ok buffer ∧
      ∀ i : Fin (2^log), ((buffer i.val).val : Goldilocks) =
        NTTRowCheck.evaluation (NTTButterfly.nodes log (value root))
          (fun j => goldValue (data[j.val]?.getD 0)) i := by
  intro log size cutoff length primitive
  obtain ⟨t,buffer,start,run,_,fields⟩ := calibrated_simd_evaluation_words eight k n root data size cutoff length primitive
  exact ⟨t,buffer,start,run,fields⟩

/-- The packed suffix writes directly into the buffer produced by the wide
stages. Its twiddle cursor comes from the extracted loop counters. -/
def simdZipBreadth (eight : Bool) (log stages : Nat) (n t : Std.Usize)
    (weight mem : Nat → Std.U64) : Result (Nat → Std.U64) := do
  let (_,_,start) ← wideExit eight n stages t (1#usize) (1#usize)
  let buffer ← widePrefix eight log (if eight then 3 else 2) weight stages mem
  packedTailWith eight start (packedZipSequence (2^log) weight) buffer

private theorem wide_reference_length (log tail k : Nat) (twid data : List Word)
    (size : data.length = 2^log) : (wideReference log tail twid k data).length = 2^log := by
  induction k generalizing data with
  | zero => exact size
  | succ k ih => exact ih _ (NativeGoldNtt.stage_length _ _ _ _ _)

/-- For full-vector-pair sizes, replacing pointwise collection by the zipped
in-place assignments preserves the complete initialized transform. -/
theorem simd_zip_eq (eight : Bool) (k : Nat) (n t : Std.Usize) (twid data : List Word) :
    let tail := if eight then 3 else 2
    let log := k+1+tail
    n.val = 2^log → t.val = n.val/2 → twid.length = 2^log → data.length = 2^log →
    simdZipBreadth eight log (k+1) n t (fun j => scalarWord (twid[j]?.getD 0))
      (fun j => scalarWord (data[j]?.getD 0)) =
    simdBreadth eight log (k+1) n t (1#usize) (1#usize)
      (fun j => scalarWord (twid[j]?.getD 0)) (fun j => scalarWord (data[j]?.getD 0)) := by
  intro tail log size half tableSize dataSize
  let lanes := if eight then 8 else 4
  have ns : n.val = 2^(k+1)*lanes := by rw [size,Nat.pow_add]; cases eight <;> rfl
  have ts : t.val = 2^(k+1)*(lanes/2) := by rw [half,ns]; cases eight <;> dsimp [lanes] <;> omega
  obtain ⟨te,me,we,run,_,_,cursor⟩ := wide_exit_exact eight n (k+1) t (1#usize) (1#usize)
    (by scalar_tac) rfl (by change n.val = 1*2^(k+1)*lanes; simpa only [Nat.one_mul] using ns) ts
  change we.val = 1*2^(k+1) at cursor
  rw [Nat.one_mul] at cursor
  have fits : we.val*4 ≤ Usize.max := by
    have hn : n.val ≤ Usize.max := by scalar_tac
    rw [cursor]
    exact (Nat.mul_le_mul_left _ (show 4 ≤ lanes by cases eight <;> decide)).trans (ns ▸ hn)
  let next := wideReference log tail twid (k+1) data
  simp only [simdZipBreadth,simdBreadth,run,bind_tc_ok,wide_prefix_buffer]
  exact (packed_zip_native_tails eight k we cursor fits twid next tableSize
    (wide_reference_length log tail (k+1) twid data dataSize)).trans
    (packed_native_tails eight (k+1) we cursor fits twid next).symm

/-- The full packed-write execution evaluates the serialized coefficients
at the native nodes in physical output order. -/
theorem calibrated_zip_evaluation_words (eight : Bool) (k : Nat) (n : Std.Usize)
    (root : Word) (data : List GoldWord) :
    let log := k+1+(if eight then 3 else 2)
    n.val = 2^log → log ≤ 10 → data.length = 2^log →
    IsPrimitiveRoot (value root) (2^(log+1)) →
    ∃ t buffer, statement.scalar_start n = ok (true,t,1#usize,1#usize) ∧
      simdZipBreadth eight log (k+1) n t
        (fun j => scalarWord ((NativeGoldNtt.twiddles log root)[j]?.getD 0))
        (fun j => scalarWord ((data.map NativeGoldSolinas.canonical)[j]?.getD 0)) = ok buffer ∧
      (∀ j, (buffer j).val < goldilocksModulus) ∧
      ∀ i : Fin (2^log), ((buffer i.val).val : Goldilocks) =
        NTTRowCheck.evaluation (NTTButterfly.nodes log (value root))
          (fun j => goldValue (data[j.val]?.getD 0)) i := by
  intro log size cutoff length primitive
  obtain ⟨t,buffer,start,run,bound,fields⟩ := calibrated_simd_evaluation_words eight (k+1) n root data
    size cutoff length primitive
  obtain ⟨u,init,half⟩ := calibrated_start n
    (size ▸ Nat.pow_le_pow_right (by decide : 0 < 2) cutoff)
  rw [start] at init
  cases init
  refine ⟨t,buffer,start,?_,bound,fields⟩
  exact (simd_zip_eq eight k n t _ _ size half (NativeGoldNtt.twiddles_length log root)
    (by simpa using length)).trans run

theorem calibrated_zip_evaluation (eight : Bool) (k : Nat) (n : Std.Usize)
    (root : Word) (data : List GoldWord) :
    let log := k+1+(if eight then 3 else 2)
    n.val = 2^log → log ≤ 10 → data.length = 2^log →
    IsPrimitiveRoot (value root) (2^(log+1)) →
    ∃ t buffer, statement.scalar_start n = ok (true,t,1#usize,1#usize) ∧
      simdZipBreadth eight log (k+1) n t
        (fun j => scalarWord ((NativeGoldNtt.twiddles log root)[j]?.getD 0))
        (fun j => scalarWord ((data.map NativeGoldSolinas.canonical)[j]?.getD 0)) = ok buffer ∧
      ∀ i : Fin (2^log), ((buffer i.val).val : Goldilocks) =
        NTTRowCheck.evaluation (NTTButterfly.nodes log (value root))
          (fun j => goldValue (data[j.val]?.getD 0)) i := by
  intro log size cutoff length primitive
  obtain ⟨t,buffer,start,run,_,fields⟩ := calibrated_zip_evaluation_words eight k n root data size cutoff length primitive
  exact ⟨t,buffer,start,run,fields⟩

/-- The three transform sizes for which the extractor runs the pinned Rust
root finder. Keep the height paired with its emitted canonical word. -/
inductive CalibratedNttSize where
  | n32 | n512 | n1024

def CalibratedNttSize.log : CalibratedNttSize → Nat
  | .n32 => 5
  | .n512 => 9
  | .n1024 => 10

def CalibratedNttSize.root : CalibratedNttSize → Word
  | .n32 => ⟨rootWord5,by decide⟩
  | .n512 => ⟨rootWord9,by decide⟩
  | .n1024 => ⟨rootWord10,by decide⟩

theorem CalibratedNttSize.root_value (domain : CalibratedNttSize) : value domain.root = NativeNTTRoots.goldilocksRoot domain.log := by
  cases domain
  · exact calibrated_root_words.1
  · exact calibrated_root_words.2.1
  · exact calibrated_root_words.2.2

theorem CalibratedNttSize.root_primitive (domain : CalibratedNttSize) : IsPrimitiveRoot (value domain.root) (2^(domain.log+1)) := by
  cases domain
  · exact calibrated_root_orders.1
  · exact calibrated_root_orders.2.1
  · exact calibrated_root_orders.2.2

/-- A stage's retained commitment code and the calibrated transform use
the same height and field root. -/
theorem stage_simd_domain (bundle : ClassicalGoldRoleBundle.Bundle) (stage : ClassicalGoldRoleBundle.Stage) :
    let code := (ClassicalGoldRoleBundle.parameters bundle stage).code
    ∃ domain : CalibratedNttSize, NativeGoldBlockCode.logSize code = domain.log ∧
      goldValue code.domainRoot = NativeNTTRoots.goldilocksRoot domain.log := by
  rcases ClassicalGoldRoleBundle.stage_calibrated_domain bundle stage with h | h | h
  · exact ⟨.n32,h.1,by rw [goldValue,h.2]; exact calibrated_root_words.1⟩
  · exact ⟨.n512,h.1,by rw [goldValue,h.2]; exact calibrated_root_words.2.1⟩
  · exact ⟨.n1024,h.1,by rw [goldValue,h.2]; exact calibrated_root_words.2.2⟩

/-- For either SIMD width and every calibrated size, the pinned root finder
selects the exact evaluation domain used by the mathematical row check. -/
theorem calibrated_zip_row_words (domain : CalibratedNttSize) (eight : Bool)
    (n : Std.Usize) (data : List GoldWord) (size : n.val = 2^domain.log)
    (length : data.length = n.val) :
    ∃ t buffer, statement.scalar_start n = ok (true,t,1#usize,1#usize) ∧
      simdZipBreadth eight domain.log (domain.log-(if eight then 3 else 2)) n t
        (fun j => scalarWord ((NativeGoldNtt.twiddles domain.log domain.root)[j]?.getD 0))
        (fun j => scalarWord ((data.map NativeGoldSolinas.canonical)[j]?.getD 0)) = ok buffer ∧
      (∀ j, (buffer j).val < goldilocksModulus) ∧
      ∀ i : Fin (2^domain.log), ((buffer i.val).val : Goldilocks) =
        NTTRowCheck.evaluation (NTTButterfly.nodes domain.log (NativeNTTRoots.goldilocksRoot domain.log))
          (fun j => goldValue (data[j.val]?.getD 0)) i := by
  rw [← domain.root_value]
  let tail := if eight then 3 else 2
  let k := domain.log-tail-1
  have stages : k+1 = domain.log-tail := by cases domain <;> cases eight <;> decide
  have height : k+1+tail = domain.log := by cases domain <;> cases eight <;> decide
  have cutoff : domain.log ≤ 10 := by cases domain <;> decide
  have result := calibrated_zip_evaluation_words eight k n domain.root data
  dsimp only at result
  rw [height] at result
  simpa only [stages] using result size cutoff (length.trans size) domain.root_primitive

theorem calibrated_zip_row (domain : CalibratedNttSize) (eight : Bool)
    (n : Std.Usize) (data : List GoldWord) (size : n.val = 2^domain.log)
    (length : data.length = n.val) :
    ∃ t buffer, statement.scalar_start n = ok (true,t,1#usize,1#usize) ∧
      simdZipBreadth eight domain.log (domain.log-(if eight then 3 else 2)) n t
        (fun j => scalarWord ((NativeGoldNtt.twiddles domain.log domain.root)[j]?.getD 0))
        (fun j => scalarWord ((data.map NativeGoldSolinas.canonical)[j]?.getD 0)) = ok buffer ∧
      ∀ i : Fin (2^domain.log), ((buffer i.val).val : Goldilocks) =
        NTTRowCheck.evaluation (NTTButterfly.nodes domain.log (NativeNTTRoots.goldilocksRoot domain.log))
          (fun j => goldValue (data[j.val]?.getD 0)) i := by
  obtain ⟨t,buffer,start,run,_,fields⟩ := calibrated_zip_row_words domain eight n data size length
  exact ⟨t,buffer,start,run,fields⟩

/-- The extracted mutable iterator restores the exact canonical inputs used
by the SIMD transform, in their original order. -/
theorem normalized_slice_words (s : Slice Std.U64) :
    statement.normalize_slice s = ok ⟨s.val.map (fun x =>
      scalarWord (NativeGoldSolinas.canonical (wireWord x))),by simpa using s.property⟩ := by
  apply normalize_slice_exact
  intro x
  obtain ⟨v,run,val⟩ := kernel_input_word x
  refine run.trans (congrArg Result.ok (UScalar.eq_of_val_eq ?_))
  have h := congrArg Fin.val val
  change v.val = (goldValue (wireWord x)).val at h
  simpa only [scalarWord_val,NativeGoldSolinas.canonical,goldValue_val] using h

/-- Normalize each stored u64 with the extracted field method before
passing the collected words to the calibrated SIMD transform. -/
def normalizedZipRow (domain : CalibratedNttSize) (eight : Bool) (n t : Std.Usize)
    (raw : List Std.U64) : Result (Nat → Std.U64) := do
  if fit : raw.length ≤ Usize.max then
    let input ← statement.normalize_slice ⟨raw,fit⟩
    simdZipBreadth eight domain.log (domain.log-(if eight then 3 else 2)) n t
      (fun j => scalarWord ((NativeGoldNtt.twiddles domain.log domain.root)[j]?.getD 0))
      (fun j => input.val[j]?.getD (scalarWord 0))
  else fail .panic

/-- Raw input words may include the extra u64 representatives above the
modulus. After the native field conversion the transform evaluates their
original field values at every calibrated node. -/
theorem normalized_zip_row_words (domain : CalibratedNttSize) (eight : Bool)
    (n : Std.Usize) (raw : List Std.U64) (size : n.val = 2^domain.log)
    (length : raw.length = n.val) :
    ∃ t buffer, statement.scalar_start n = ok (true,t,1#usize,1#usize) ∧
      normalizedZipRow domain eight n t raw = ok buffer ∧
      (∀ j, (buffer j).val < goldilocksModulus) ∧
      ∀ i : Fin (2^domain.log), ((buffer i.val).val : Goldilocks) =
        NTTRowCheck.evaluation (NTTButterfly.nodes domain.log (NativeNTTRoots.goldilocksRoot domain.log))
          (fun j => goldValue (wireWord (raw[j.val]?.getD 0#u64))) i := by
  let data := raw.map wireWord
  have fit : raw.length ≤ Usize.max := by rw [length]; scalar_tac
  have input : (fun j : Nat => (raw.map (fun x => scalarWord
      (NativeGoldSolinas.canonical (wireWord x))))[j]?.getD (scalarWord 0)) =
      (fun j => scalarWord ((data.map NativeGoldSolinas.canonical)[j]?.getD 0)) := by
    funext j
    simp only [data,List.getElem?_map]
    cases raw[j]? <;> rfl
  obtain ⟨t,buffer,start,run,bound,fields⟩ := calibrated_zip_row_words domain eight n data size
    (by simpa [data] using length)
  refine ⟨t,buffer,start,?_,bound,?_⟩
  · simp only [normalizedZipRow,fit,↓reduceDIte]
    rw [normalized_slice_words (⟨raw,fit⟩ : Slice Std.U64)]
    rw [← input] at run
    exact run
  · intro i
    have coeff : (fun j : Fin (2^domain.log) => goldValue (wireWord (raw[j.val]?.getD 0#u64))) =
        (fun j => goldValue (data[j.val]?.getD 0)) := by
      funext j
      have hj : j.val < raw.length := by rw [length,size]; exact j.isLt
      simp [data,List.getElem?_map,List.getElem?_eq_getElem hj]
    rw [coeff]
    exact fields i

theorem normalized_zip_row (domain : CalibratedNttSize) (eight : Bool)
    (n : Std.Usize) (raw : List Std.U64) (size : n.val = 2^domain.log)
    (length : raw.length = n.val) :
    ∃ t buffer, statement.scalar_start n = ok (true,t,1#usize,1#usize) ∧
      normalizedZipRow domain eight n t raw = ok buffer ∧
      ∀ i : Fin (2^domain.log), ((buffer i.val).val : Goldilocks) =
        NTTRowCheck.evaluation (NTTButterfly.nodes domain.log (NativeNTTRoots.goldilocksRoot domain.log))
          (fun j => goldValue (wireWord (raw[j.val]?.getD 0#u64))) i := by
  obtain ⟨t,buffer,start,run,_,fields⟩ := normalized_zip_row_words domain eight n raw size length
  exact ⟨t,buffer,start,run,fields⟩

/-- A claimed row that passes native field equality at each output of the
initialized transform has the verifier's polynomial evaluation semantics. -/
theorem compared_zip_row (domain : CalibratedNttSize) (eight : Bool) (n t : Std.Usize)
    (raw : List Std.U64) (buffer : Nat → Std.U64) (claimed : Fin (2^domain.log) → Std.U64)
    (size : n.val = 2^domain.log) (length : raw.length = n.val)
    (start : statement.scalar_start n = ok (true,t,1#usize,1#usize))
    (run : normalizedZipRow domain eight n t raw = ok buffer)
    (accepted : ∀ i, statement.native_field.equal_words (buffer i.val) (claimed i) = ok true) :
    ∀ i, goldValue (wireWord (claimed i)) =
      NTTRowCheck.evaluation (NTTButterfly.nodes domain.log (NativeNTTRoots.goldilocksRoot domain.log))
        (fun j => goldValue (wireWord (raw[j.val]?.getD 0#u64))) i := by
  obtain ⟨u,out,init,exec,fields⟩ := normalized_zip_row domain eight n raw size length
  rw [start] at init
  cases init
  rw [run] at exec
  cases exec
  intro i
  have same := accepted i
  rw [equal_words_exact] at same
  have eqn := of_decide_eq_true (Result.ok.inj same)
  exact eqn.symm.trans (fields i)

/-- A single successful native row comparison transfers the complete
transform result to the claimed vector, including its length. -/
theorem accepted_folded_row (domain : CalibratedNttSize) (eight : Bool) (n t : Std.Usize)
    (raw : List Std.U64) (buffer : Nat → Std.U64) (expected claimed : alloc.vec.Vec Std.U64)
    (size : n.val = 2^domain.log) (length : raw.length = n.val)
    (start : statement.scalar_start n = ok (true,t,1#usize,1#usize))
    (run : normalizedZipRow domain eight n t raw = ok buffer)
    (stored : expected.val = List.ofFn (fun i : Fin (2^domain.log) => buffer i.val))
    (accepted : statement.native_field.folded_row_mismatch expected claimed = ok false) :
    claimed.val.map (fun x => goldValue (wireWord x)) =
      List.ofFn (NTTRowCheck.evaluation (NTTButterfly.nodes domain.log (NativeNTTRoots.goldilocksRoot domain.log))
        (fun j => goldValue (wireWord (raw[j.val]?.getD 0#u64)))) := by
  obtain ⟨u,out,init,exec,fields⟩ := normalized_zip_row domain eight n raw size length
  rw [start] at init
  cases init
  rw [run] at exec
  cases exec
  rw [folded_row_mismatch_exact] at accepted
  have same := Result.ok.inj accepted
  simp only [decide_eq_false_iff_not,not_not] at same
  rw [← same,stored,List.map_ofFn]
  congr 1
  funext i
  exact fields i

/-- The mismatch branch on the stored transform agrees in both directions
with the canonical-residue comparison used by the verifier's checkRows. -/
theorem folded_row_branch_exact (domain : CalibratedNttSize) (eight : Bool) (n t : Std.Usize)
    (raw : List Std.U64) (buffer : Nat → Std.U64) (expected claimed : alloc.vec.Vec Std.U64)
    (size : n.val = 2^domain.log) (length : raw.length = n.val)
    (start : statement.scalar_start n = ok (true,t,1#usize,1#usize))
    (run : normalizedZipRow domain eight n t raw = ok buffer)
    (stored : expected.val = List.ofFn (fun i : Fin (2^domain.log) => buffer i.val)) :
    ∃ reference, NativeGoldNtt.forward domain.log domain.root (raw.map wireWord) = some reference ∧
      statement.native_field.folded_row_mismatch expected claimed =
        ok (decide (reference.map goldCanonical ≠ (claimed.val.map wireWord).map goldCanonical)) := by
  have dataSize : (raw.map wireWord).length = 2^domain.log := by simpa using length.trans size
  have valid : 4 ≤ domain.log ∧ domain.log ≤ 31 := by cases domain <;> decide
  let reference := NativeGoldNtt.forwardData domain.log domain.root (raw.map wireWord)
  have forward : NativeGoldNtt.forward domain.log domain.root (raw.map wireWord) = some reference := by
    simp [NativeGoldNtt.forward,valid,dataSize,reference]
  refine ⟨reference,forward,?_⟩
  have self := accepted_folded_row domain eight n t raw buffer expected expected size length start run stored
    (by rw [folded_row_mismatch_exact]; simp)
  have mathRow := NativeGoldNttMeaning.forward_evaluation _ _ _ _ forward domain.root_primitive
  rw [domain.root_value] at mathRow
  have coeff : (fun j : Fin (2^domain.log) => goldValue ((raw.map wireWord)[j.val]?.getD 0)) =
      (fun j => goldValue (wireWord (raw[j.val]?.getD 0#u64))) := by
    funext j
    have hj : j.val < raw.length := by rw [length,size]; exact j.isLt
    simp [List.getElem?_map,List.getElem?_eq_getElem hj]
  rw [coeff] at mathRow
  rw [folded_row_mismatch_exact,self,← mathRow]
  have eqv : reference.map goldValue = claimed.val.map (fun x => goldValue (wireWord x)) ↔
      reference.map goldCanonical = (claimed.val.map wireWord).map goldCanonical := by
    constructor
    · intro h
      simpa only [List.map_map,Function.comp_def,goldValue_val] using congrArg (List.map (fun x : Goldilocks => x.val)) h
    · intro h
      simpa only [List.map_map,Function.comp_def,goldCanonical_cast] using congrArg (List.map (fun x : Nat => (x : Goldilocks))) h
  simp only [ne_eq,eqv]

/-- The extracted caller clones all raw words, passes that clone as a
mutable slice, and compares the vector restored from the returned slice. -/
theorem compare_transformed_slice {T : Type} (ops : statement.native_field.RowTransform T)
    (table : T) (raw claimed : alloc.vec.Vec Std.U64) (output : Slice Std.U64)
    (call : ops.transform_slice table ⟨raw.val,raw.property⟩ = ok output) :
    statement.native_field.compare_transformed ops table raw claimed =
      statement.native_field.folded_row_mismatch ⟨output.val,output.property⟩ claimed := by
  have cloned : alloc.vec.CloneVec.clone statement.native_field.Goldilocks.Insts.CoreCloneClone raw = ok raw := by
    obtain ⟨copy,run,same⟩ := WP.spec_imp_exists (Slice.clone_spec
      (s := (⟨raw.val,raw.property⟩ : Slice Std.U64))
      (clone := statement.native_field.Goldilocks.Insts.CoreCloneClone.clone) (fun _ _ => rfl))
    cases same
    exact run
  simp only [statement.native_field.compare_transformed,cloned,bind_tc_ok,
    alloc.vec.Vec.deref_mut,lift,call,statement.native_field.folded_row_mismatch]

/-- The caller's mismatch branch is the verifier comparison once the
transform callback produces the modeled words in its returned slice. -/
theorem folded_callback_branch {T : Type} (ops : statement.native_field.RowTransform T) (table : T)
    (domain : CalibratedNttSize) (eight : Bool) (n t : Std.Usize)
    (raw claimed : alloc.vec.Vec Std.U64) (output : Slice Std.U64) (buffer : Nat → Std.U64)
    (size : n.val = 2^domain.log) (length : raw.val.length = n.val)
    (start : statement.scalar_start n = ok (true,t,1#usize,1#usize))
    (run : normalizedZipRow domain eight n t raw.val = ok buffer)
    (call : ops.transform_slice table ⟨raw.val,raw.property⟩ = ok output)
    (words : output.val = List.ofFn (fun i : Fin (2^domain.log) => buffer i.val)) :
    ∃ reference, NativeGoldNtt.forward domain.log domain.root (raw.val.map wireWord) = some reference ∧
      statement.native_field.compare_transformed ops table raw claimed =
        ok (decide (reference.map goldCanonical ≠ (claimed.val.map wireWord).map goldCanonical)) := by
  rw [compare_transformed_slice ops table raw claimed output call]
  exact folded_row_branch_exact domain eight n t raw.val buffer _ claimed size length start run words

/-- Run the native clone, transform and comparison in the parent loop's
zip order, stopping at the first mismatched evaluation row. -/
def compareNativeFoldedRows {T : Type} (ops : statement.native_field.RowTransform T) (table : T) :
    List (alloc.vec.Vec Std.U64 × alloc.vec.Vec Std.U64) → Result Bool
  | [] => ok true
  | (coefficients,evaluations)::rest => do
      if ← statement.native_field.compare_transformed ops table coefficients evaluations then
        ok false
      else
        compareNativeFoldedRows ops table rest

private def foldedWireRow (target : System.Platform.numBits = 64) (row : alloc.vec.Vec Std.U64) :
    NativeLookupRequestWire.Row :=
  ⟨row.val.map wireWord,by
    rw [List.length_map]
    have fits := row.property
    have capacity := Usize.max_succ_eq_pow
    rw [target] at capacity
    omega⟩

/-- The checked sequence has the same result as the model once each native
callback executes the linked transform on its coefficient row. -/
theorem native_folded_row_loop_exact {T : Type} (target : System.Platform.numBits = 64)
    (ops : statement.native_field.RowTransform T) (table : T) (domain : CalibratedNttSize)
    (pairs : List (alloc.vec.Vec Std.U64 × alloc.vec.Vec Std.U64))
    (step : ∀ pair ∈ pairs, ∃ reference,
      NativeGoldNtt.forward domain.log domain.root (pair.1.val.map wireWord) = some reference ∧
      statement.native_field.compare_transformed ops table pair.1 pair.2 =
        ok (decide (reference.map goldCanonical ≠ (pair.2.val.map wireWord).map goldCanonical))) :
    compareNativeFoldedRows ops table pairs =
      ok (NativeGoldNttRelationData.checkRows domain.log domain.root
        (pairs.map (fun pair => foldedWireRow target pair.1))
        (pairs.map (fun pair => foldedWireRow target pair.2))) := by
  induction pairs with
  | nil => rfl
  | cons pair rest ih =>
      obtain ⟨reference,forward,compared⟩ := step pair (List.mem_cons_self ..)
      have later := ih (fun entry member => step entry (List.mem_cons_of_mem _ member))
      obtain ⟨co,ev⟩ := pair
      by_cases agrees : reference.map goldCanonical = (ev.val.map wireWord).map goldCanonical <;>
        simp_all [compareNativeFoldedRows,NativeGoldNttRelationData.checkRows,foldedWireRow,bind_tc_ok]

/-- After the dimension checks and table lookup, the folded comparison
consumes exactly the typed proof's two row arrays. -/
theorem native_folded_check_from_rows {T : Type} (target : System.Platform.numBits = 64)
    (ops : statement.native_field.RowTransform T) (table : T) (domain : CalibratedNttSize)
    (tables : NativeGoldBlockCode.Tables) (shape : NativeGoldNttRelationWire.Shape)
    (proof : NativeGoldNttRelationWire.Proof) (co ev : List (alloc.vec.Vec Std.U64))
    (dimensions : NativeGoldNttRelationData.dimensions shape proof = true)
    (size : NativeGoldNttRelationWire.log shape.polynomialSize.val = domain.log)
    (loaded : tables.load domain.log = some domain.root)
    (coefficients : co.map (foldedWireRow target) = proof.coefficients.val)
    (evaluations : ev.map (foldedWireRow target) = proof.evaluations.val)
    (step : ∀ pair ∈ co.zip ev, ∃ reference,
      NativeGoldNtt.forward domain.log domain.root (pair.1.val.map wireWord) = some reference ∧
      statement.native_field.compare_transformed ops table pair.1 pair.2 =
        ok (decide (reference.map goldCanonical ≠ (pair.2.val.map wireWord).map goldCanonical))) :
    compareNativeFoldedRows ops table (co.zip ev) =
      ok (calibratedNttFoldedCheck target tables shape proof) := by
  have arity := dimensions
  simp only [NativeGoldNttRelationData.dimensions,Bool.and_eq_true,decide_eq_true_eq] at arity
  have coLength : co.length = shape.width.val := by
    simpa only [List.length_map,arity.1.1] using congrArg List.length coefficients
  have evLength : ev.length = shape.width.val := by
    simpa only [List.length_map,arity.1.2] using congrArg List.length evaluations
  have sameLength : co.length = ev.length := coLength.trans evLength.symm
  have first : (co.zip ev).map (fun pair => foldedWireRow target pair.1) = proof.coefficients.val := by
    change (co.zip ev).map (foldedWireRow target ∘ Prod.fst) = _
    rw [← List.map_map, List.map_fst_zip sameLength.le,coefficients]
  have second : (co.zip ev).map (fun pair => foldedWireRow target pair.2) = proof.evaluations.val := by
    change (co.zip ev).map (foldedWireRow target ∘ Prod.snd) = _
    rw [← List.map_map, List.map_snd_zip sameLength.ge,evaluations]
  rw [native_folded_row_loop_exact target ops table domain _ step,first,second,
    calibrated_ntt_folded_check_exact]
  simp only [NativeGoldNttRelationData.check,dimensions,ite_true,size,loaded]

/-- A native transform trace for each row discharges the folded
comparison obligation using the same table and dispatch for the entire zip. -/
theorem native_folded_check_from_transform_traces {T : Type} (target : System.Platform.numBits = 64)
    (ops : statement.native_field.RowTransform T) (table : T) (domain : CalibratedNttSize)
    (eight : Bool) (n t : Std.Usize) (tables : NativeGoldBlockCode.Tables)
    (shape : NativeGoldNttRelationWire.Shape) (proof : NativeGoldNttRelationWire.Proof)
    (co ev : List (alloc.vec.Vec Std.U64))
    (dimensions : NativeGoldNttRelationData.dimensions shape proof = true)
    (shapeSize : NativeGoldNttRelationWire.log shape.polynomialSize.val = domain.log)
    (loaded : tables.load domain.log = some domain.root)
    (coefficients : co.map (foldedWireRow target) = proof.coefficients.val)
    (evaluations : ev.map (foldedWireRow target) = proof.evaluations.val)
    (size : n.val = 2^domain.log)
    (start : statement.scalar_start n = ok (true,t,1#usize,1#usize))
    (trace : ∀ pair ∈ co.zip ev, ∃ (output : Slice Std.U64) (buffer : Nat → Std.U64),
      pair.1.val.length = n.val ∧
      normalizedZipRow domain eight n t pair.1.val = ok buffer ∧
      ops.transform_slice table ⟨pair.1.val,pair.1.property⟩ = ok output ∧
      output.val = List.ofFn (fun i : Fin (2^domain.log) => buffer i.val)) :
    compareNativeFoldedRows ops table (co.zip ev) =
      ok (calibratedNttFoldedCheck target tables shape proof) := by
  apply native_folded_check_from_rows target ops table domain tables shape proof co ev
    dimensions shapeSize loaded coefficients evaluations
  intro pair member
  obtain ⟨output,buffer,length,run,call,words⟩ := trace pair member
  exact folded_callback_branch ops table domain eight n t pair.1 pair.2 output buffer
    size length start run call words

end HasteBootsExtractedStatement
