module
public import FormalProof4FHE.HasteBoots.NativeGoldAccumulatorCarryQueries
@[expose] public section

namespace FormalProof4FHE.HasteBoots.NativeGoldAccumulatorShiftFold
open NativeGoldAccumulatorArithmeticMiss (Flat)
open NativeGoldAccumulatorCarryQueries (encodeBranch)
open NativeGoldCoefficientsQuery (Pair)
open NativeGoldPackedMeaning (pairValue)
open NativeGoldPackedFoldQuery (query)
open NativeGoldTailSource (fold step)
open NativeFields (Goldilocks)
open PackedSumcheckSubclaim (Query)
open scoped Matrix
noncomputable section

abbrev SemanticPair := MatrixFold.Pair (F := Goldilocks) (Lane := Fin 4)

def evaluate : List SemanticPair → Flat → Flat
  | [],s => s
  | p::ps,s => evaluate ps (fun i => p false *ᵥ s (2*i) + p true *ᵥ s (2*i+1))

theorem native (ps : List Pair) (s : Flat) : evaluate (ps.map (pairValue 4)) s = fold 4 ps s := by
  induction ps generalizing s with
  | nil => rfl
  | cons p ps ih => exact ih (step 4 p s)

theorem append (ps qs : List SemanticPair) (s : Flat) :
    evaluate (ps++qs) s = evaluate qs (evaluate ps s) := by
  induction ps generalizing s with
  | nil => rfl
  | cons p ps ih => exact ih _

/-- A typed row query acts on a contiguous block at either ciphertext half. -/
theorem block {n : ℕ} (q : Query Goldilocks 4 n) (s : Flat) (half : ℕ) :
    evaluate q.toList s half = q.fold (fun cell => s (2^n*half+(FlatMatrixFold.index n cell).val)) := by
  induction q generalizing s with
  | nil => simp [evaluate,Query.toList,Query.fold,FlatMatrixFold.index]
  | @cons n p t ih =>
    rw [Query.toList,evaluate,ih,Query.fold]
    apply congrArg t.fold
    funext cell
    simp only [MatrixFold.foldFirst,Fintype.sum_bool,FlatMatrixFold.index_succ_val,
      Bool.false_eq_true,ite_false,ite_true,Nat.add_zero]
    rw [add_comm]
    have lo (k : ℕ) : 2*(2^n*half+k) = 2^(n+1)*half+2*k := by rw [pow_succ]; ring
    rw [lo,Nat.add_assoc]

def nextRow (block : ℕ) := 1024*(block/1024)+(block+1)%1024

/-- The row advances modulo 1024 within its own ciphertext half, with all
eight coefficient bits and the lane index preserved. -/
def shiftedTable (s : Flat) : Flat := fun cell => s (256*nextRow (cell/256)+cell%256)

theorem coefficient_block (front : List Pair) (size : front.length = 8) (s : Flat) (b : ℕ) :
    fold 4 front (shiftedTable s) b = fold 4 front s (nextRow b) := by
  apply NativeGoldAccumulatorDuplicate.fold_block
  intro j bound
  rw [size] at bound ⊢
  change shiftedTable s (256*b+j) = s (256*nextRow b+j)
  rw [shiftedTable,show (256*b+j)/256=b by omega,show (256*b+j)%256=j by omega]

theorem shifted_rows (middle : List Pair) (size : middle.length = 10) (s : Flat) (half : ℕ) :
    ((AccumulatorShiftQueries.shifted (query 4 middle)).map (fun q => evaluate q.toList s half)).sum =
      fold 4 middle (fun b => s (nextRow b)) half := by
  simp only [block]
  let q := query 4 middle
  let table : Fin (2^middle.length) → Fin 4 → Goldilocks := fun i => s (2^middle.length*half+i.val)
  have eq := AccumulatorShiftQueries.shifted_fold_flat q table
  rw [←native,←NativeGoldPackedFoldQuery.query_list,block]
  apply eq.trans
  apply congrArg q.fold
  funext cell
  have h := (FlatMatrixFold.index middle.length cell).isLt
  dsimp only [table,nextRow]
  generalize (FlatMatrixFold.index middle.length cell).val = k at *
  rw [size] at h ⊢
  change s (1024*half+(k+1)%1024) = s (1024*((1024*half+k)/1024)+(1024*half+k+1)%1024)
  congr 1
  omega

private theorem step_sum (p : Pair) (fs : List Flat) :
    (fs.map (fun f => step 4 p f 0)).sum = step 4 p fs.sum 0 := by
  induction fs with
  | nil => simp [step]
  | cons f fs ih =>
    rw [List.map_cons,List.sum_cons,ih,List.sum_cons]
    simp only [step,Pi.add_apply,Matrix.mulVec_add]
    abel

/-- The sum of all native carry answers, including wrap, equals a single
ordinary compression of the cyclically shifted full source table. -/
theorem shifted_fold (shape : NativeGoldAccumulatorWire.Shape) (width : NativeUsizeMessage.Usize)
    (four : width.val = 4) (front middle : List Pair) (last : Pair)
    (c : NativeGoldAccumulatorWire.coefficientVariables shape width = some 8)
    (r : NativeGoldAccumulatorWire.rowVariables shape = 10)
    (size : front.length = 8) (rows : middle.length = 10) (branches : List (List Pair))
    (ok : NativeGoldAccumulatorQueries.shiftQueries shape width (front++middle++[last]) = some branches)
    (s : Flat) : (branches.map (fun branch => fold 4 branch s 0)).sum =
      fold 4 (front++middle++[last]) (shiftedTable s) 0 := by
  have eq := NativeGoldAccumulatorCarryQueries.shifted_value shape width four front middle [last]
    (size ▸ c) (rows ▸ r) branches ok
  let qs := AccumulatorShiftQueries.shifted (query 4 middle)
  let fs := qs.map (fun q => evaluate q.toList (fold 4 front s))
  have sem := congrArg (List.map (fun ps => evaluate ps s 0)) eq
  simp only [List.map_map,Function.comp_def,native,encodeBranch,List.replicate_zero,List.append_nil,
    append,List.map_cons,List.map_nil,evaluate] at sem
  change branches.map (fun branch => fold 4 branch s 0) = qs.map (fun q => step 4 last (evaluate q.toList (fold 4 front s)) 0) at sem
  rw [sem]
  have packed : fs.sum = fold 4 middle (fold 4 front (shiftedTable s)) := by
    funext half
    have sumAt (xs : List Flat) : xs.sum half = (xs.map (fun f => f half)).sum := by
      induction xs with
      | nil => rfl
      | cons f xs ih => simp only [List.sum_cons,Pi.add_apply,ih,List.map_cons]
    rw [sumAt]
    simp only [fs,qs,List.map_map,Function.comp_def]
    rw [shifted_rows middle rows,funext (coefficient_block front size s)]
  have sum := step_sum last fs
  rw [packed] at sum
  simpa only [fs,List.map_map,Function.comp_def,NativeGoldTailSource.fold_append,fold] using sum

open NativeGoldAccumulatorCorrection (correctionTable)
open NativeGoldAccumulatorEndpointValues (lanes)
open NativeGoldAccumulatorProgram

def residual (input output : Flat) (initial final : NativeLookupRequestWire.Row) (wrap last : ℕ) : Flat :=
  (shiftedTable input-output)-(correctionTable wrap initial-correctionTable last final)

/-- For an accepted native run, accurate answers to the carry queries and
the ordinary output query force the full cyclic residual to fold to zero. -/
theorem accepted_zero {M : Type} (ctx : Context) (choose : NativeGoldBatchPcsProgram.Scheduler M)
    (memory : M) (world : InputIndexedOracle.World) (work : Prepared) (progress : NativeGoldNttRelationOpenings.Progress M)
    (verified : (OracleProgram.run (program ctx choose memory) world).run.1 = .verification work (.done progress))
    (width : work.queries.bound.first.parameters.width.val = 4) (n : ctx.shape.polynomialSize.val = 1024)
    (padded : ctx.shape.paddedRounds.val = 1024) (rounds : ctx.shape.rounds.val ≤ 1024)
    (front middle : List Pair) (last : Pair) (base : work.queries.compression.pairs = front++middle++[last])
    (size : front.length = 8) (rows : middle.length = 10)
    (input output : Flat) (inputValues outputValues : NativeLookupRequestWire.Table) (answer : NativeLookupRequestWire.Row)
    (atInput : ctx.proof.values.val[0]? = some inputValues) (atOutput : ctx.proof.values.val[3]? = some outputValues)
    (atRow : outputValues.val[0]? = some answer) (branches : List (List Pair))
    (built : NativeGoldAccumulatorQueries.shiftQueries ctx.shape work.queries.bound.first.parameters.width
      work.queries.compression.pairs = some branches)
    (accurate : (inputValues.val.drop 2).map (fun r => lanes 4 r.val) = branches.map (fun q => fold 4 q input 0))
    (outputAccurate : lanes 4 answer.val = fold 4 work.queries.compression.pairs output 0) :
    fold 4 work.queries.compression.pairs (residual input output ctx.initial ctx.final
      (ctx.shape.paddedRounds.val-1) (ctx.shape.rounds.val-1)) 0 = 0 := by
  have facts := initialized ctx choose memory world work progress verified
  have four := facts.width.trans width
  have valid := (NativeGoldAccumulatorWire.binding_origin _ _ _ _ _ world _ facts.origin.bound).2.1
  simp only [NativeGoldAccumulatorWire.valid,Bool.and_eq_true,decide_eq_true_eq] at valid
  have il : ctx.initial.val.length = 2048 := by rw [valid.1.1.1.2.1,n]
  have fl := valid.1.1.1.2.2.trans il
  have prep := facts.origin.expected
  rw [base] at prep built
  have corr := NativeGoldAccumulatorCorrection.prepared_corrections ctx.shape ctx.initial ctx.final front middle last
    ctx.proof.values work.expected prep four n padded rounds il fl size rows
  have rv : NativeGoldAccumulatorWire.rowVariables ctx.shape = 10 := by
    rw [NativeGoldAccumulatorWire.rowVariables,padded]; decide
  have cv : NativeGoldAccumulatorWire.coefficientVariables ctx.shape work.queries.bound.first.parameters.width = some 8 := by
    rw [NativeGoldAccumulatorWire.coefficientVariables,width,n]; decide
  have check := NativeGoldAccumulatorCorrection.continuity work.expected _ inputValues outputValues answer atInput atOutput atRow
    (fun i => facts.lanes i.val (by rw [four]; exact i.isLt))
  rw [accurate,shifted_fold ctx.shape _ width front middle last cv rv size rows branches built input,
    outputAccurate,base,corr.1,corr.2] at check
  rw [base,residual]
  simp only [NativeGoldNttCompressionRounds.fold_sub,Pi.sub_apply]
  exact sub_eq_zero.mpr (by simpa only [NativeGoldAccumulatorCorrection.fold_correctionTable front middle last _ _ size rows] using check)

end
end FormalProof4FHE.HasteBoots.NativeGoldAccumulatorShiftFold
