module
public import FormalProof4FHE.HasteBoots.NativeGoldMonomialPower
public import FormalProof4FHE.HasteBoots.NativeGoldMatrixAccumulate
@[expose] public section

/-! Native public monomial evaluation. Only paddedRounds*width raw words
are allocated; the complete polynomial table is not materialized. Native
bit reversal, repeated squaring, coefficient matrices, row folding and the
shared half accumulator retain their original operation order. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldMonomialEvaluation
open NativeGoldPbsPublicInputs (Plan)
open NativeGoldCoefficientsQuery (Pair)
open NativeFieldRepresentation (GoldWord)
open NativeGoldBlockCode (Tables)
open NativeUsizeMessage (Usize)
open NativeGoldMonomialPower (power)

def stage (width : ℕ) (pair : Pair) (multiplier : GoldWord) (values : List GoldWord) : Option (List GoldWord) :=
  (NativeGoldMatrixAccumulate.apply width pair.zero values (List.replicate width 0)).bind (fun zero =>
    (NativeGoldMatrixAccumulate.apply width pair.one values (List.replicate width 0)).map (fun one =>
      (zero.zip one).map (fun pair => NativeGoldArithmetic.add pair.1 (NativeGoldArithmetic.mul multiplier pair.2))))
def coefficientLoop (width count : ℕ) (phase : GoldWord) : List Pair → ℕ → List GoldWord → Option (List GoldWord)
  | [],_,values => some values
  | pair::rest,bit,values =>
      (stage width pair (power phase (2^(count-bit))) values).bind (coefficientLoop width count phase rest (bit+1))
def row (plan : Plan) (width : Usize) (root : NativeGoldSolinas.Word) (query : List Pair) (position : ℕ) : Option (List GoldWord) :=
  match plan.rotations[position]? with
  | none => some (List.replicate width.val 0)
  | some rotation =>
      let nbits := plan.n.val.log2
      let coefficient := nbits-width.val.log2
      let phase := power (NativeGoldSolinas.raw root) rotation.val
      let values := List.ofFn (fun lane : Fin width.val =>
        let reversed := if nbits = 0 then 0 else NativeGoldNtt.reverse nbits lane.val
        power phase (2*reversed+1))
      coefficientLoop width.val coefficient phase (query.take coefficient) 0 values
def rows (plan : Plan) (width : Usize) (root : NativeGoldSolinas.Word) (query : List Pair) : Option (List GoldWord) :=
  ((List.range plan.paddedRounds.val).mapM (row plan width root query)).map List.flatten
def evaluateRoot (plan : Plan) (width : Usize) (query : List Pair) (vars : Usize) (root : NativeGoldSolinas.Word) : Option (List GoldWord) :=
  let coefficient := plan.n.val.log2-width.val.log2
  (rows plan width root query).bind (fun rows =>
    (NativeGoldPackedFold.evaluate ⟨plan.paddedRounds.val.log2,width.val,rows⟩ ((query.drop coefficient).take (vars.val-1-coefficient))).bind (fun values =>
      (query[vars.val-1]?).bind (fun half =>
        (NativeGoldMatrixAccumulate.apply width.val half.zero values (List.replicate width.val 0)).bind (fun result =>
          NativeGoldMatrixAccumulate.apply width.val half.one values result))))
def valid (width : Usize) (query : List Pair) (vars : Usize) : Bool :=
  decide (query.length = vars.val) && query.all (fun pair =>
    NativeGoldMatrix.validate pair.zero width.val && NativeGoldMatrix.validate pair.one width.val)
def evaluate (tables : Tables) (plan : Plan) (width : Usize) (query : List Pair) : Option (List GoldWord) :=
  (NativeGoldMonomialWire.variableCount plan width).bind (fun vars =>
    if valid width query vars then (NativeGoldMonomialWire.table tables plan.n).bind (evaluateRoot plan width query vars) else none)

theorem row_padding (plan : Plan) (width : Usize) (root : NativeGoldSolinas.Word) (query : List Pair) (position : ℕ)
    (padding : plan.rotations[position]? = none) : row plan width root query position = some (List.replicate width.val 0) := by
  simp only [row,padding]
theorem accumulate_length (width : ℕ) (matrix : NativeGoldMatrix.Matrix) (values initial out : List GoldWord)
    (computed : NativeGoldMatrixAccumulate.apply width matrix values initial = some out) : out.length = width := by
  unfold NativeGoldMatrixAccumulate.apply at computed
  split at computed
  · split at computed
    · cases Option.some.inj computed
      exact NativeGoldMatrixAccumulate.payload_length _ _ _ _
    · cases computed
  · cases computed
theorem stage_length (width : ℕ) (pair : Pair) (multiplier : GoldWord) (values out : List GoldWord)
    (computed : stage width pair multiplier values = some out) : out.length = width := by
  obtain ⟨zero,zeroAt,rest⟩ := Option.bind_eq_some_iff.mp computed
  obtain ⟨one,oneAt,same⟩ := Option.map_eq_some_iff.mp rest
  cases same
  simp only [List.length_map,List.length_zip,
    accumulate_length _ _ _ _ _ zeroAt,accumulate_length _ _ _ _ _ oneAt,Nat.min_self]
theorem coefficientLoop_length (width count : ℕ) (phase : GoldWord) (query : List Pair) (bit : ℕ) (values out : List GoldWord)
    (size : values.length = width) (computed : coefficientLoop width count phase query bit values = some out) : out.length = width := by
  induction query generalizing bit values with
  | nil => cases Option.some.inj computed; exact size
  | cons pair rest ih =>
      obtain ⟨next,nextAt,later⟩ := Option.bind_eq_some_iff.mp computed
      exact ih _ _ (stage_length _ _ _ _ _ nextAt) later
theorem row_length (plan : Plan) (width : Usize) (root : NativeGoldSolinas.Word) (query : List Pair) (position : ℕ) (out : List GoldWord)
    (computed : row plan width root query position = some out) : out.length = width.val := by
  unfold row at computed
  split at computed
  · cases Option.some.inj computed
    exact List.length_replicate
  · exact coefficientLoop_length _ _ _ _ _ _ _ List.length_ofFn computed
theorem rows_length (plan : Plan) (width : Usize) (root : NativeGoldSolinas.Word) (query : List Pair) (out : List GoldWord)
    (computed : rows plan width root query = some out) : out.length = plan.paddedRounds.val*width.val := by
  obtain ⟨blocks,blocksAt,same⟩ := Option.map_eq_some_iff.mp computed
  cases same
  have related := NativeGoldNttRelationData.mapM_related _ _ _ blocksAt
  have sizes : blocks.map List.length = List.replicate plan.paddedRounds.val width.val := by
    have helper : ∀ indices blocks, List.Forall₂ (fun position block => row plan width root query position = some block) indices blocks →
        blocks.map List.length = List.replicate indices.length width.val := by
      intro indices blocks related
      induction related with
      | nil => rfl
      | cons head tail ih => simp only [List.map_cons,row_length _ _ _ _ _ _ head,List.length_cons,List.replicate_succ,ih]
    simpa only [List.length_range] using helper _ _ related
  rw [List.length_flatten,sizes,List.sum_replicate]
  simp
theorem evaluate_origin (tables : Tables) (plan : Plan) (width : Usize) (query : List Pair) (out : List GoldWord)
    (computed : evaluate tables plan width query = some out) :
    ∃ vars root, NativeGoldMonomialWire.variableCount plan width = some vars ∧ valid width query vars = true ∧
      NativeGoldMonomialWire.table tables plan.n = some root ∧ evaluateRoot plan width query vars root = some out := by
  obtain ⟨vars,varsAt,rest⟩ := Option.bind_eq_some_iff.mp computed
  split at rest
  · obtain ⟨root,rootAt,last⟩ := Option.bind_eq_some_iff.mp rest
    exact ⟨vars,root,varsAt,‹valid width query vars = true›,rootAt,last⟩
  · cases rest

end FormalProof4FHE.HasteBoots.NativeGoldMonomialEvaluation
