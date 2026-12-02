module
public import FormalProof4FHE.HasteBoots.NativeGoldNttLinkEvents
public import FormalProof4FHE.HasteBoots.NativeGoldNttRelationProgram
public import FormalProof4FHE.HasteBoots.NativeGoldNttMeaning
public import FormalProof4FHE.HasteBoots.NativeGoldPackedChallengeMeaning
@[expose] public section

/-! Deterministic meaning of one accepted native folded NTT link.

Claimed (`link_cases`): for the facts of one accepted run and arbitrary flat
tables `co`, `ev` whose native packed folds at every batch query equal the
batch claims, either some received folded polynomial differs from the
row-point fold of its table while having the same packed evaluation at the
compression query (`LinkCompressionMiss`), or the transform relation holds for
the folds of the tables at all `width` row points (`RowsPass`).

Supporting lemmas: linearity and locality of `NativeGoldTailSource.fold`, the
row tail of a source query as a tensor-weighted sum, the cell geometry
`2^coefficientVariables*width = 2^log polynomialSize`, and the cell witness of
a compression miss.

Not claimed: any probability bound, that the batch claims hold for committed
sources (they are hypotheses here), or anything about the transcript. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldNttLinkMeaning
open NativeFields (Goldilocks)
open NativeFieldRepresentation (GoldWord goldValue)
open NativeGoldCoefficientsQuery (Pair)
open NativeGoldPackedMeaning (pairValue)
open NativeGoldTailSource (step fold)
open NativeGoldNttLinkEvents (block sourceRows transform cells proposed points CompressionMiss LinkCompressionMiss)
open NativeGoldNttRelationWire (Shape log coefficientVariables rowVariables)
open NativeLookupRequestWire (Row)
open scoped BigOperators Matrix
noncomputable section

/-! ### Linearity and locality of the native packed fold -/

theorem step_add (w : ℕ) (pair : Pair) (a b : ℕ → Fin w → Goldilocks) :
    step w pair (a+b) = step w pair a + step w pair b := by
  funext position
  simp only [step,Pi.add_apply,Matrix.mulVec_add]
  abel
theorem step_smul (w : ℕ) (pair : Pair) (scalar : Goldilocks) (a : ℕ → Fin w → Goldilocks) :
    step w pair (scalar • a) = scalar • step w pair a := by
  funext position
  simp only [step,Pi.smul_apply,Matrix.mulVec_smul,smul_add]
theorem fold_add (w : ℕ) (pairs : List Pair) (a b : ℕ → Fin w → Goldilocks) :
    fold w pairs (a+b) = fold w pairs a + fold w pairs b := by
  induction pairs generalizing a b with
  | nil => rfl
  | cons pair rest ih =>
      change fold w rest (step w pair (a+b)) = fold w rest (step w pair a) + fold w rest (step w pair b)
      rw [step_add,ih]
theorem fold_smul (w : ℕ) (pairs : List Pair) (scalar : Goldilocks) (a : ℕ → Fin w → Goldilocks) :
    fold w pairs (scalar • a) = scalar • fold w pairs a := by
  induction pairs generalizing a with
  | nil => rfl
  | cons pair rest ih =>
      change fold w rest (step w pair (scalar • a)) = scalar • fold w rest (step w pair a)
      rw [step_smul,ih]

/-- The native packed fold as a linear map on flat tables. -/
def foldLinear (w : ℕ) (pairs : List Pair) : (ℕ → Fin w → Goldilocks) →ₗ[Goldilocks] (ℕ → Fin w → Goldilocks) where
  toFun := fold w pairs
  map_add' := fold_add w pairs
  map_smul' := fold_smul w pairs
theorem fold_sub (w : ℕ) (pairs : List Pair) (a b : ℕ → Fin w → Goldilocks) :
    fold w pairs (a-b) = fold w pairs a - fold w pairs b := map_sub (foldLinear w pairs) a b
theorem fold_weighted {Index : Type} [Fintype Index] (w : ℕ) (pairs : List Pair) (weight : Index → Goldilocks)
    (tables : Index → ℕ → Fin w → Goldilocks) :
    fold w pairs (∑ index, weight index • tables index) = ∑ index, weight index • fold w pairs (tables index) := by
  change foldLinear w pairs (∑ index, weight index • tables index) = ∑ index, weight index • foldLinear w pairs (tables index)
  rw [map_sum]
  exact Finset.sum_congr rfl (fun index _ => map_smul _ _ _)

/-- Output cell `p` of a fold reads only source cells `p*2^n .. p*2^n+2^n-1`. -/
theorem fold_local (w : ℕ) (pairs : List Pair) (a b : ℕ → Fin w → Goldilocks) (p q : ℕ)
    (same : ∀ cell < 2^pairs.length, a (p*2^pairs.length+cell) = b (q*2^pairs.length+cell)) :
    fold w pairs a p = fold w pairs b q := by
  induction pairs generalizing a b with
  | nil =>
      have first := same 0 (by simp only [List.length_nil,pow_zero,Nat.lt_one_iff])
      change a p = b q
      simpa only [List.length_nil,pow_zero,mul_one,add_zero] using first
  | cons pair rest ih =>
      apply ih
      intro cell bound
      have small : 2*cell+1 < 2^(pair::rest).length := by rw [List.length_cons,pow_succ]; omega
      have low := same (2*cell) (by omega)
      have high := same (2*cell+1) small
      have lowLeft : 2*(p*2^rest.length+cell) = p*2^(pair::rest).length+2*cell := by rw [List.length_cons,pow_succ]; ring
      have lowRight : 2*(q*2^rest.length+cell) = q*2^(pair::rest).length+2*cell := by rw [List.length_cons,pow_succ]; ring
      have highLeft : 2*(p*2^rest.length+cell)+1 = p*2^(pair::rest).length+(2*cell+1) := by rw [lowLeft]; ring
      have highRight : 2*(q*2^rest.length+cell)+1 = q*2^(pair::rest).length+(2*cell+1) := by rw [lowRight]; ring
      simp only [step]
      rw [highLeft,highRight,lowLeft,lowRight,low,high]

/-- A fold read at cell zero depends only on the first `2^n` source cells. -/
theorem fold_congr (w : ℕ) (pairs : List Pair) (a b : ℕ → Fin w → Goldilocks)
    (same : ∀ cell < 2^pairs.length, a cell = b cell) : fold w pairs a 0 = fold w pairs b 0 :=
  fold_local w pairs a b 0 0 (fun cell bound => by simpa only [zero_mul,zero_add] using same cell bound)

/-! ### Row pairs are scalar matrices; the row tail is a tensor-weighted sum -/

/-- The pair `(1-p)·I, p·I`. -/
def scalarPair (w : ℕ) (p : Goldilocks) : MatrixFold.Pair (F := Goldilocks) (Lane := Fin w) :=
  fun bit => (if bit then p else 1-p) • (1 : Matrix (Fin w) (Fin w) Goldilocks)

theorem identity_value (w : ℕ) (scalar : GoldWord) (matrix : NativeGoldMatrix.Matrix)
    (computed : NativeGoldNttRelationData.identity w scalar = some matrix) :
    NativeGoldMatrixWeights.value w matrix = goldValue scalar • (1 : Matrix (Fin w) (Fin w) Goldilocks) := by
  obtain ⟨_,_,_,same⟩ := (NativeGoldMatrix.checked_iff _ _ _).mp computed
  subst same
  rw [NativeGoldPackedChallengeMeaning.matrix_value w _ (fun i j => if i = j then goldValue scalar else 0)]
  · funext i j
    simp only [Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,mul_ite,mul_one,mul_zero]
  · simp only [List.map_flatten,List.map_ofFn,Function.comp_def,apply_ite goldValue,show goldValue 0 = 0 from rfl]

theorem rowPair_value (w : ℕ) (point : GoldWord) (pair : Pair)
    (computed : NativeGoldNttRelationData.rowPair w point = some pair) :
    pairValue w pair = scalarPair w (goldValue point) := by
  obtain ⟨zero,zeroAt,rest⟩ := Option.bind_eq_some_iff.mp computed
  obtain ⟨one,oneAt,same⟩ := Option.map_eq_some_iff.mp rest
  subst same
  funext bit
  cases bit
  · simp only [pairValue,scalarPair,Bool.false_eq_true,ite_false]
    rw [identity_value w _ zero zeroAt,NativeGoldArithmetic.sub_value]
    rfl
  · simp only [pairValue,scalarPair,ite_true]
    exact identity_value w _ one oneAt

/-- Folding a table through scalar row pairs is the tensor-weighted sum of its first cells. -/
theorem tail_fold (w : ℕ) (ps : List Goldilocks) (tail : List Pair)
    (related : List.Forall₂ (fun p pair => pairValue w pair = scalarPair w p) ps tail) (source : ℕ → Fin w → Goldilocks) :
    fold w tail source 0 = ∑ row : MatrixFold.Cube ps.length,
      PackedEqualityCube.weight (fun i : Fin ps.length => ps.get i) row • source (FlatMatrixFold.index ps.length row).val := by
  induction related generalizing source with
  | nil =>
      change source 0 = ∑ row : Unit, PackedEqualityCube.weight (fun i : Fin 0 => ([] : List Goldilocks).get i) row •
        source (FlatMatrixFold.index 0 row).val
      have one : PackedEqualityCube.weight (fun i : Fin 0 => ([] : List Goldilocks).get i) (() : MatrixFold.Cube 0) = 1 :=
        PackedEqualityCube.weight_zero _ _
      rw [Fintype.sum_unique]
      exact (one_smul Goldilocks (source 0)).symm.trans (congrArg (fun scalar => scalar • source 0) one.symm)
  | @cons p pair ps tail head _ ih =>
      change fold w tail (step w pair source) 0 = ∑ cell : Bool × MatrixFold.Cube ps.length,
        PackedEqualityCube.weight (fun i : Fin (ps.length+1) => (p::ps).get i) cell •
          source (FlatMatrixFold.index (ps.length+1) cell).val
      rw [ih,Fintype.sum_prod_type,Fintype.sum_bool,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro row _
      rw [PackedEqualityCube.weight_succ,PackedEqualityCube.weight_succ,FlatMatrixFold.index_succ_val,
        FlatMatrixFold.index_succ_val]
      change PackedEqualityCube.weight (fun i : Fin ps.length => ps.get i) row •
          step w pair source (FlatMatrixFold.index ps.length row).val =
        (p*PackedEqualityCube.weight (fun i : Fin ps.length => ps.get i) row) •
            source (2*(FlatMatrixFold.index ps.length row).val+1) +
          ((1-p)*PackedEqualityCube.weight (fun i : Fin ps.length => ps.get i) row) •
            source (2*(FlatMatrixFold.index ps.length row).val+0)
      simp only [step,head,scalarPair,Bool.false_eq_true,ite_false,ite_true,Matrix.smul_mulVec,Matrix.one_mulVec,
        smul_add,smul_smul,add_zero]
      rw [add_comm,mul_comm p,mul_comm (1-p)]

/-- `tail_fold` for a point given as a function on `Fin n`. -/
theorem tail_fold_point (w n : ℕ) (ps : List Goldilocks) (tail : List Pair)
    (related : List.Forall₂ (fun p pair => pairValue w pair = scalarPair w p) ps tail)
    (point : Fin n → Goldilocks) (count : ps.length = n) (read : ∀ i : Fin n, ps[i.val]? = some (point i))
    (source : ℕ → Fin w → Goldilocks) :
    fold w tail source 0 = ∑ row : MatrixFold.Cube n,
      PackedEqualityCube.weight point row • source (FlatMatrixFold.index n row).val := by
  subst count
  have same : point = fun i : Fin ps.length => ps.get i := by
    funext i
    have value := read i
    rw [List.getElem?_eq_getElem i.isLt] at value
    exact (Option.some.inj value).symm
  subst same
  exact tail_fold w ps tail related source

/-! ### Cell geometry -/

theorem log_pow (k : ℕ) : log (2^k) = k := by
  rw [log,Nat.size_pow,Nat.add_sub_cancel]

/-- Two powers of two, the smaller dividing the larger, split the larger exponent. -/
theorem size_split (n w : ℕ) (wPower : NativeGoldNttRelationWire.powerOfTwo w = true)
    (nPower : NativeGoldNttRelationWire.powerOfTwo n = true) (le : w ≤ n) : 2^log (n/w)*w = 2^log n ∧ 0 < w := by
  simp only [NativeGoldNttRelationWire.powerOfTwo,decide_eq_true_eq] at wPower nPower
  obtain ⟨wPositive,wAt⟩ := wPower
  obtain ⟨_,nAt⟩ := nPower
  refine ⟨?_,Nat.pos_of_ne_zero wPositive⟩
  have exponent : log w ≤ log n := by
    rw [wAt,nAt] at le
    exact (Nat.pow_le_pow_iff_right (by norm_num)).mp le
  have quotient : n/w = 2^(log n-log w) := by
    conv_lhs => rw [nAt,wAt]
    exact Nat.pow_div exponent (by norm_num)
  rw [quotient,log_pow]
  have product : 2^(log n-log w)*2^log w = 2^log n := by rw [← pow_add,Nat.sub_add_cancel exponent]
  rwa [← wAt] at product

/-- Shape validation gives `2^coefficientVariables*width = 2^log polynomialSize` and `0 < width`. -/
theorem shape_size (shape : Shape) (pp : NativeBrakedownContext.Parameters NativeGoldBlockCode.Stored)
    (valid : NativeGoldNttRelationWire.validate shape pp = true) :
    2^coefficientVariables shape*shape.width.val = 2^log shape.polynomialSize.val ∧ 0 < shape.width.val := by
  simp only [NativeGoldNttRelationWire.validate,Bool.and_eq_true,decide_eq_true_eq] at valid
  exact size_split _ _ valid.1.1.1.1.2 valid.1.1.1.2 valid.1.1.2

/-- Cell `cell` of polynomial row `row` is flat cell `row*2^cv+cell`. -/
theorem cells_block (L cv w : ℕ) (size : 2^cv*w = 2^L) (positive : 0 < w) (table : ℕ → Fin w → Goldilocks)
    (row cell : ℕ) (bound : cell < 2^cv) : cells L w (block L table row) cell = table (row*2^cv+cell) := by
  funext lane
  have inside : cell*w+lane.val < 2^L := by
    rw [← size]
    have := lane.isLt
    nlinarith
  have address : row*2^L+(cell*w+lane.val) = lane.val+(row*2^cv+cell)*w := by rw [← size]; ring
  have quotient : (row*2^L+(cell*w+lane.val))/w = row*2^cv+cell := by
    rw [address,Nat.add_mul_div_right _ _ positive,Nat.div_eq_of_lt lane.isLt,zero_add]
  have remainder : (row*2^L+(cell*w+lane.val))%w = lane.val := by
    rw [address,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt lane.isLt]
  have transport : ∀ (position : ℕ) (other : Fin w), position = row*2^cv+cell → other = lane →
      table position other = table (row*2^cv+cell) lane := by
    rintro _ _ rfl rfl
    rfl
  exact (dite_eq_left inside).trans ((dite_eq_left positive).trans (transport _ _ quotient (Fin.ext remainder)))

/-- The raw packed table of a received row agrees with the cells of its field view. -/
theorem value_cells (L cv w : ℕ) (size : 2^cv*w = 2^L) (words : List GoldWord) (cell : ℕ) (bound : cell < 2^cv) :
    NativeGoldPackedMeaning.value ⟨cv,w,words⟩ cell = cells L w (proposed L words) cell := by
  funext lane
  have inside : cell*w+lane.val < 2^L := by
    rw [← size]
    have := lane.isLt
    nlinarith
  unfold cells
  rw [dite_eq_left inside]
  rfl

theorem cells_fold {r : ℕ} (L w : ℕ) (point : Fin r → Goldilocks) (rows : MatrixFold.Cube r → Fin (2^L) → Goldilocks) :
    cells L w (NTTRowCheck.fold point rows) = ∑ row, PackedEqualityCube.weight point row • cells L w (rows row) := by
  funext cell lane
  by_cases inside : cell*w+lane.val < 2^L
  · simp only [cells,NTTRowCheck.fold,dite_eq_left inside,Finset.sum_apply,Pi.smul_apply]
  · simp only [cells,dite_eq_right inside,Finset.sum_apply,Pi.smul_apply,smul_zero,Finset.sum_const_zero]

/-- Two different polynomials have different cell tables at some cell below `count`. -/
theorem cells_ne (L w count : ℕ) (size : count*w = 2^L) (received correct : Fin (2^L) → Goldilocks)
    (different : received ≠ correct) : ∃ cell < count, cells L w received cell ≠ cells L w correct cell := by
  obtain ⟨index,differs⟩ := Function.ne_iff.mp different
  have positive : 0 < w := Nat.pos_of_ne_zero (fun zero => by
    rw [zero,mul_zero] at size
    exact (Nat.two_pow_pos L).ne size)
  have inside : index.val/w*w+index.val%w < 2^L := by rw [Nat.div_add_mod']; exact index.isLt
  have address : (⟨index.val/w*w+index.val%w,inside⟩ : Fin (2^L)) = index := Fin.ext (Nat.div_add_mod' _ _)
  have read : ∀ poly : Fin (2^L) → Goldilocks,
      cells L w poly (index.val/w) ⟨index.val%w,Nat.mod_lt _ positive⟩ = poly index :=
    fun poly => (dite_eq_left inside).trans (congrArg poly address)
  refine ⟨index.val/w,Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm,size]; exact index.isLt),fun same => differs ?_⟩
  rw [← read received,← read correct,same]

/-- A compression miss is witnessed by two cell tables that differ below `2^query.length`
and have the same packed fold. -/
theorem CompressionMiss.cells_ne {L w : ℕ} {query : List Pair} {received correct : Fin (2^L) → Goldilocks}
    (miss : CompressionMiss L w query received correct) (size : 2^query.length*w = 2^L) :
    (∃ cell < 2^query.length, cells L w received cell ≠ cells L w correct cell) ∧
      fold w query (cells L w received) 0 = fold w query (cells L w correct) 0 :=
  ⟨NativeGoldNttLinkMeaning.cells_ne L w _ size received correct miss.1,miss.2⟩

/-! ### One source query on the original table -/

/-- Compression followed by scalar row pairs evaluates the compression of the row-point fold. -/
theorem source_fold (L rv cv w : ℕ) (size : 2^cv*w = 2^L) (positive : 0 < w) (pairs tail : List Pair)
    (count : pairs.length = cv) (ps : List Goldilocks)
    (related : List.Forall₂ (fun p pair => pairValue w pair = scalarPair w p) ps tail)
    (point : Fin rv → Goldilocks) (psCount : ps.length = rv) (read : ∀ i : Fin rv, ps[i.val]? = some (point i))
    (table : ℕ → Fin w → Goldilocks) :
    fold w (pairs++tail) table 0 = fold w pairs (cells L w (NTTRowCheck.fold point (sourceRows L rv table))) 0 := by
  subst count
  rw [NativeGoldTailSource.fold_append,tail_fold_point w rv ps tail related point psCount read,cells_fold,fold_weighted,
    Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro row _
  rw [Pi.smul_apply]
  congr 1
  apply fold_local
  intro cell bound
  rw [zero_mul,zero_add]
  exact (cells_block L pairs.length w size positive table _ cell bound).symm

/-- One side of a link: the received row `j` and the row-point fold of the table have the
same packed evaluation at the compression query. -/
theorem side_fold (shape : Shape) (size : 2^coefficientVariables shape*shape.width.val = 2^log shape.polynomialSize.val)
    (positive : 0 < shape.width.val) (compression : List Pair) (count : compression.length = coefficientVariables shape)
    (values : List GoldWord) (pointRows : List (List GoldWord))
    (pointsAt : NativeGoldNttRelationData.rowPoints shape values = some pointRows)
    (rows : List Row) (rowCount : rows.length = shape.width.val)
    (queries : List NativeGoldPcsWire.Query) (claims : List Row)
    (queried : List.Forall₂ (fun point query => NativeGoldNttRelationData.sourceQuery shape compression point = some query)
      pointRows queries)
    (compressed : List.Forall₂ (fun row value => NativeGoldNttRelationData.compressedValue shape compression row = some value)
      rows claims)
    (table : ℕ → Fin shape.width.val → Goldilocks)
    (opened : ∀ (j : ℕ) (query : NativeGoldPcsWire.Query) (value : Row), queries[j]? = some query → claims[j]? = some value →
      value.val.map goldValue = List.ofFn (fold shape.width.val query.models table 0))
    (j : Fin shape.width.val) :
    fold shape.width.val compression
        (cells (log shape.polynomialSize.val) shape.width.val
          (proposed (log shape.polynomialSize.val) (((rows.map (fun row => row.val))[j.val]?).getD []))) 0 =
      fold shape.width.val compression
        (cells (log shape.polynomialSize.val) shape.width.val
          (NTTRowCheck.fold (points shape.width.val (rowVariables shape) values j)
            (sourceRows (log shape.polynomialSize.val) (rowVariables shape) table))) 0 := by
  obtain ⟨valueCount,pointRowsAt,pointCount⟩ := NativeGoldNttRelationData.rowPoints_spec shape values pointRows pointsAt
  have rowBound : j.val < rows.length := by rw [rowCount]; exact j.isLt
  have claimBound : j.val < claims.length := by rw [← compressed.length_eq]; exact rowBound
  have pointBound : j.val < pointRows.length := by rw [pointCount]; exact j.isLt
  have queryBound : j.val < queries.length := by rw [← queried.length_eq]; exact pointBound
  have rowRead : ((rows.map (fun row => row.val))[j.val]?).getD [] = rows[j.val].val := by
    rw [List.getElem?_map,List.getElem?_eq_getElem rowBound]
    rfl
  rw [rowRead]
  obtain ⟨result,evaluated,packed⟩ := Option.bind_eq_some_iff.mp (compressed.get rowBound claimBound)
  have resultAt := NativeGoldNttRelationData.vector_spec _ _ packed
  have native : result.map goldValue = List.ofFn (fold shape.width.val compression
      (NativeGoldPackedMeaning.value ⟨coefficientVariables shape,shape.width.val,rows[j.val].val⟩) 0) :=
    NativeGoldTailSource.evaluation ⟨coefficientVariables shape,shape.width.val,rows[j.val].val⟩ compression result evaluated
  have claim := opened j.val queries[j.val] claims[j.val] (List.getElem?_eq_getElem queryBound)
    (List.getElem?_eq_getElem claimBound)
  have claimAt : (claims.get ⟨j.val,claimBound⟩).val = result := resultAt
  change (claims.get ⟨j.val,claimBound⟩).val.map goldValue = _ at claim
  rw [claimAt,native] at claim
  have folds := List.ofFn_injective claim
  obtain ⟨tail,tailAt,models⟩ := NativeGoldNttRelationData.sourceQuery_spec shape compression _ _
    (queried.get pointBound queryBound)
  change (queries.get ⟨j.val,queryBound⟩).models = _ at models
  change _ = fold shape.width.val (queries.get ⟨j.val,queryBound⟩).models table 0 at folds
  rw [models] at folds
  have pointRead : pointRows.get ⟨j.val,pointBound⟩ =
      (values.drop (j.val*rowVariables shape)).take (rowVariables shape) := by
    change pointRows[j.val] = _
    simp only [pointRowsAt,List.getElem_map,List.getElem_range]
  rw [pointRead] at tailAt
  have room : j.val*rowVariables shape+rowVariables shape ≤ values.length := by
    rw [valueCount]
    have next := Nat.mul_le_mul_right (rowVariables shape) (Nat.succ_le_of_lt j.isLt)
    rw [Nat.succ_mul] at next
    exact next
  have related : List.Forall₂ (fun p pair => pairValue shape.width.val pair = scalarPair shape.width.val p)
      (((values.drop (j.val*rowVariables shape)).take (rowVariables shape)).map goldValue) tail := by
    rw [List.forall₂_map_left_iff]
    exact tailAt.imp (fun _ _ made => rowPair_value _ _ _ made)
  have psCount : (((values.drop (j.val*rowVariables shape)).take (rowVariables shape)).map goldValue).length =
      rowVariables shape := by
    rw [List.length_map,List.length_take,List.length_drop]
    omega
  have read : ∀ i : Fin (rowVariables shape),
      (((values.drop (j.val*rowVariables shape)).take (rowVariables shape)).map goldValue)[i.val]? =
        some (points shape.width.val (rowVariables shape) values j i) := by
    intro i
    have inside : j.val*rowVariables shape+i.val < values.length := by have := i.isLt; omega
    rw [List.getElem?_map,List.getElem?_take,ite_eq_left i.isLt,List.getElem?_drop,List.getElem?_eq_getElem inside]
    simp only [points,List.getElem?_eq_getElem inside,Option.map_some,Option.getD_some]
  rw [← source_fold (log shape.polynomialSize.val) (rowVariables shape) (coefficientVariables shape) shape.width.val size
    positive compression tail count _ related _ psCount read table,← folds]
  exact (fold_congr shape.width.val compression _ _ (fun cell bound =>
    value_cells (log shape.polynomialSize.val) (coefficientVariables shape) shape.width.val size _ cell
      (by rw [← count]; exact bound))).symm

/-- The local transform check, read on field views of row `j`. -/
theorem checked_transform (exponent : ℕ) (root : NativeGoldSolinas.Word) (co ev : List Row)
    (checked : List.Forall₂ (fun a b => ∃ expected, NativeGoldNtt.forward exponent root a.val = some expected ∧
      expected.map NativeFieldRepresentation.goldCanonical = b.val.map NativeFieldRepresentation.goldCanonical) co ev)
    (primitive : IsPrimitiveRoot (NativeGoldSolinas.value root) (2^(exponent+1)))
    (j : ℕ) (coBound : j < co.length) :
    transform exponent (NativeGoldSolinas.value root) (proposed exponent (((co.map (fun row => row.val))[j]?).getD [])) =
      proposed exponent (((ev.map (fun row => row.val))[j]?).getD []) := by
  have evBound : j < ev.length := by rw [← checked.length_eq]; exact coBound
  have coRead : ((co.map (fun row => row.val))[j]?).getD [] = co[j].val := by
    rw [List.getElem?_map,List.getElem?_eq_getElem coBound]
    rfl
  have evRead : ((ev.map (fun row => row.val))[j]?).getD [] = ev[j].val := by
    rw [List.getElem?_map,List.getElem?_eq_getElem evBound]
    rfl
  rw [coRead,evRead]
  obtain ⟨expected,forwarded,canonical⟩ := checked.get coBound evBound
  have meaning := NativeGoldNttMeaning.forward_canonical_evaluation exponent root _ expected _ forwarded canonical primitive
  change ev[j].val.map goldValue = List.ofFn (transform exponent (NativeGoldSolinas.value root) (proposed exponent co[j].val))
    at meaning
  funext index
  have entry := congrArg (fun words : List Goldilocks => words[index.val]?) meaning
  simp only [List.getElem?_map,List.getElem?_ofFn,dite_eq_left index.isLt] at entry
  cases wordAt : ev[j].val[index.val]? with
  | none => rw [wordAt] at entry; cases entry
  | some word =>
      rw [wordAt] at entry
      simp only [proposed,wordAt,Option.getD_some]
      exact (Option.some.inj entry).symm

/-! ### The link -/

/-- One accepted native folded NTT link: a compression miss on some received folded
polynomial, or the transform relation on the folds at all row points. -/
theorem link_cases {Memory : Type} (ctx : NativeGoldNttRelationProgram.Context)
    (choose : NativeGoldBatchPcsProgram.Scheduler Memory) (memory : Memory) (world : InputIndexedOracle.World)
    (work : NativeGoldNttRelationSampling.Prepared) (progress : NativeGoldNttRelationOpenings.Progress Memory)
    (facts : NativeGoldNttRelationProgram.Facts ctx choose memory world work progress)
    (root : NativeGoldSolinas.Word)
    (loaded : ctx.tables.load (log ctx.shape.polynomialSize.val) = some root)
    (primitive : IsPrimitiveRoot (NativeGoldSolinas.value root) (2^(log ctx.shape.polynomialSize.val+1)))
    (co ev : ℕ → Fin ctx.shape.width.val → Goldilocks)
    (coClaims : ∀ (j : ℕ) (query : NativeGoldPcsWire.Query) (value : Row),
      work.obligations.queries.val[j]? = some query → work.obligations.coefficients.val[j]? = some value →
      value.val.map goldValue = List.ofFn (fold ctx.shape.width.val query.models co 0))
    (evClaims : ∀ (j : ℕ) (query : NativeGoldPcsWire.Query) (value : Row),
      work.obligations.queries.val[j]? = some query → work.obligations.evaluations.val[j]? = some value →
      value.val.map goldValue = List.ofFn (fold ctx.shape.width.val query.models ev 0)) :
    LinkCompressionMiss (log ctx.shape.polynomialSize.val) (rowVariables ctx.shape) work.compression.pairs co ev
        (points ctx.shape.width.val (rowVariables ctx.shape) work.rows.values)
        (ctx.proof.coefficients.val.map (fun row => row.val)) (ctx.proof.evaluations.val.map (fun row => row.val)) ∨
      NTTRowCheck.RowsPass (transform (log ctx.shape.polynomialSize.val) (NativeGoldSolinas.value root))
        (sourceRows (log ctx.shape.polynomialSize.val) (rowVariables ctx.shape) co)
        (sourceRows (log ctx.shape.polynomialSize.val) (rowVariables ctx.shape) ev)
        (points ctx.shape.width.val (rowVariables ctx.shape) work.rows.values) := by
  classical
  have bound := NativeGoldNttRelationWire.binding_origin ctx.tables ctx.parent ctx.shape ctx.coefficients ctx.evaluations
    world work.bound facts.binding
  obtain ⟨size,positive⟩ := shape_size ctx.shape ctx.coefficients.parameters bound.1
  have sampled := NativeGoldNttRelationSampling.program_origin ctx.tables ctx.parent ctx.shape ctx.coefficients
    ctx.evaluations ctx.proof ctx.fieldFuel world work facts.origin.sampled
  have pointsAt := sampled.2.2.2.1
  obtain ⟨dimensions,stored,storedAt,checked⟩ := NativeGoldNttRelationData.check_spec ctx.tables ctx.shape ctx.proof facts.folded
  have sameRoot : stored = root := Option.some.inj (storedAt.symm.trans loaded)
  subst sameRoot
  simp only [NativeGoldNttRelationData.dimensions,Bool.and_eq_true,decide_eq_true_eq] at dimensions
  obtain ⟨⟨coCount,evCount⟩,_⟩ := dimensions
  obtain ⟨queried,coCompressed,evCompressed⟩ := NativeGoldNttRelationData.prepare_spec ctx.shape ctx.proof work.points
    work.compression.pairs work.obligations facts.obligations
  have count : work.compression.pairs.length = coefficientVariables ctx.shape := by
    rw [NativeGoldNttRelationSampling.Compression.pairs,List.length_map]
    exact facts.compressionCount
  have coFold := side_fold ctx.shape size positive work.compression.pairs count work.rows.values work.points pointsAt
    ctx.proof.coefficients.val coCount work.obligations.queries.val work.obligations.coefficients.val queried coCompressed
    co coClaims
  have evFold := side_fold ctx.shape size positive work.compression.pairs count work.rows.values work.points pointsAt
    ctx.proof.evaluations.val evCount work.obligations.queries.val work.obligations.evaluations.val queried evCompressed
    ev evClaims
  by_cases coWrong : ∃ j : Fin ctx.shape.width.val,
      proposed (log ctx.shape.polynomialSize.val) (((ctx.proof.coefficients.val.map (fun row => row.val))[j.val]?).getD []) ≠
        NTTRowCheck.fold (points ctx.shape.width.val (rowVariables ctx.shape) work.rows.values j)
          (sourceRows (log ctx.shape.polynomialSize.val) (rowVariables ctx.shape) co)
  · obtain ⟨j,wrong⟩ := coWrong
    exact Or.inl ⟨j,false,wrong,coFold j⟩
  by_cases evWrong : ∃ j : Fin ctx.shape.width.val,
      proposed (log ctx.shape.polynomialSize.val) (((ctx.proof.evaluations.val.map (fun row => row.val))[j.val]?).getD []) ≠
        NTTRowCheck.fold (points ctx.shape.width.val (rowVariables ctx.shape) work.rows.values j)
          (sourceRows (log ctx.shape.polynomialSize.val) (rowVariables ctx.shape) ev)
  · obtain ⟨j,wrong⟩ := evWrong
    exact Or.inl ⟨j,true,wrong,evFold j⟩
  right
  intro j
  have coRight := Classical.not_not.mp (not_exists.mp coWrong j)
  have evRight := Classical.not_not.mp (not_exists.mp evWrong j)
  rw [← coRight,← evRight]
  exact checked_transform (log ctx.shape.polynomialSize.val) stored ctx.proof.coefficients.val ctx.proof.evaluations.val
    checked primitive j.val (by rw [coCount]; exact j.isLt)

end
end FormalProof4FHE.HasteBoots.NativeGoldNttLinkMeaning
