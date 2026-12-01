module
public import FormalProof4FHE.HasteBoots.NativeGoldLagrangeWeights
public import FormalProof4FHE.HasteBoots.NativeGoldMatrixWeights
public import FormalProof4FHE.HasteBoots.NativeGoldWeightLayout
public import FormalProof4FHE.HasteBoots.NativeGoldPackedMeaning
public import FormalProof4FHE.HasteBoots.NativePackedZeroFirst
public import FormalProof4FHE.HasteBoots.PackedSumcheckSubclaim
@[expose] public section

/-! The native packed challenge constructor computes one raw Lagrange vector
per output lane and copies even/odd entries into row-major matrices. No
canonicalization or alternative field-equivalent matrix is substituted. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldPackedChallengePair
open NativeFieldRepresentation (GoldWord goldValue)
open NativeFields (Goldilocks goldilocksModulus)
open NativeGoldCoefficientsQuery (Pair)
open NativeGoldLagrangeWeights (weights mapM_project)
open scoped BigOperators

def select (width : ℕ) (bit : Bool) (values : List GoldWord) : Option (List GoldWord) :=
  (List.ofFn (fun lane : Fin width => lane)).mapM (fun lane => values[2*lane.val+if bit then 1 else 0]?)

def rows (width : ℕ) (point : GoldWord) : Option (List GoldWord × List GoldWord) :=
  (weights (2*width) point).bind (fun values =>
    (select width false values).bind (fun zero => (select width true values).map (fun one => (zero,one))))

def build (width : ℕ) (blocks : List (List GoldWord × List GoldWord)) : Option Pair :=
  (NativeGoldMatrix.checked width (blocks.flatMap Prod.fst)).bind (fun zero =>
    (NativeGoldMatrix.checked width (blocks.flatMap Prod.snd)).map (fun one => ⟨zero,one⟩))

def challengePair (challenges : List GoldWord) : Option Pair :=
  let width := challenges.length
  if width = 0 ∨ ¬width*width < 2^64 ∨ ¬2*width < 2^64 then none else
    (challenges.mapM (rows width)).bind (build width)

noncomputable section

theorem select_value (width : ℕ) (bit : Bool) (values : List GoldWord) (coefficients : Fin (2*width) → Goldilocks)
    (meaning : values.map goldValue = List.ofFn coefficients) :
    (select width bit values).map (List.map goldValue) =
      some (List.ofFn (fun lane => coefficients (NativePackedInterpolation.nodeIndex (bit,lane)))) := by
  have atIndex (index : Fin (2*width)) : (values[index.val]?).map goldValue = some (coefficients index) := by
    have actual := congrArg (fun list : List Goldilocks => list[index.val]?) meaning
    simpa only [List.getElem?_map,List.getElem?_ofFn,dite_eq_left index.isLt] using actual
  have actual := mapM_project (List.ofFn (fun lane : Fin width => lane))
    (fun lane => values[2*lane.val+if bit then 1 else 0]?) goldValue
    (fun lane => coefficients (NativePackedInterpolation.nodeIndex (bit,lane)))
    (fun lane _ => atIndex (NativePackedInterpolation.nodeIndex (bit,lane)))
  simpa only [select,List.map_ofFn,Function.comp_def] using actual

def coefficients (width : ℕ) (small : 2*width ≤ goldilocksModulus) (point : GoldWord) (bit : Bool) : Fin width → Goldilocks :=
  fun lane => (Lagrange.basis Finset.univ (NativePackedInterpolation.consecutive goldilocksModulus small)
    (NativePackedInterpolation.nodeIndex (bit,lane))).eval (goldValue point)

/-- Both rows come from one original raw weight computation. Successful
accesses and their exact even/odd meanings are derived internally. -/
theorem rows_value (width : ℕ) (small : 2*width ≤ goldilocksModulus) (point : GoldWord) :
    (rows width point).map (fun pair => (pair.1.map goldValue,pair.2.map goldValue)) =
      some (List.ofFn (coefficients width small point false),List.ofFn (coefficients width small point true)) := by
  obtain ⟨values,computed,meaning⟩ := NativeGoldLagrangeWeights.weights_complete (2*width) small point
  have zero := select_value width false values _ meaning
  have one := select_value width true values _ meaning
  obtain ⟨zeroRow,zeroRead,zeroValue⟩ := Option.map_eq_some_iff.mp zero
  obtain ⟨oneRow,oneRead,oneValue⟩ := Option.map_eq_some_iff.mp one
  simp only [rows,computed,zeroRead,oneRead,Option.bind_some,Option.map_some,zeroValue,oneValue]
  rfl

private theorem flatten_length (blocks : List (List GoldWord × List GoldWord)) (width : ℕ)
    (sizes : ∀ block ∈ blocks, block.1.length = width ∧ block.2.length = width) :
    (blocks.flatMap Prod.fst).length = blocks.length*width ∧ (blocks.flatMap Prod.snd).length = blocks.length*width := by
  induction blocks with
  | nil => simp
  | cons block rest ih =>
      have current := sizes block List.mem_cons_self
      have previous := ih (fun entry member => sizes entry (List.mem_cons_of_mem block member))
      simp only [List.flatMap_cons,List.length_append,List.length_cons,current.1,current.2,previous.1,previous.2,Nat.succ_mul]
      omega

private theorem flatMap_ofFn {A B : Type} {n : ℕ} (f : Fin n → A) (g : A → List B) :
    (List.ofFn f).flatMap g = (List.ofFn (fun i => g (f i))).flatten := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.ofFn_succ,List.flatMap_cons,List.flatten_cons,ih]

/-- Native construction validates the actual complete raw payload. Original
row order, every input lane and both branch matrices are retained. -/
theorem challenge_complete (width : ℕ) (challenges : Fin width → GoldWord)
    (positive : width ≠ 0) (squareFits : width*width < 2^64) (small : 2*width ≤ goldilocksModulus) :
    ∃ pair, challengePair (List.ofFn challenges) = some pair ∧
      NativeGoldMatrix.validate pair.zero width = true ∧ NativeGoldMatrix.validate pair.one width = true ∧
      pair.zero.values.map goldValue = (List.ofFn (fun row => List.ofFn (coefficients width small (challenges row) false))).flatten ∧
      pair.one.values.map goldValue = (List.ofFn (fun row => List.ofFn (coefficients width small (challenges row) true))).flatten := by
  have interpreted := mapM_project (List.ofFn challenges) (rows width)
    (fun pair => (pair.1.map goldValue,pair.2.map goldValue))
    (fun point => (List.ofFn (coefficients width small point false),List.ofFn (coefficients width small point true)))
    (fun point _ => rows_value width small point)
  obtain ⟨blocks,computed,meaning⟩ := Option.map_eq_some_iff.mp interpreted
  simp only [List.map_ofFn,Function.comp_def] at meaning
  have count : blocks.length = width := by
    have lengths := congrArg List.length meaning
    simpa only [List.length_map,List.length_ofFn] using lengths
  have sizes : ∀ block ∈ blocks, block.1.length = width ∧ block.2.length = width := by
    intro block member
    have mapped : (block.1.map goldValue,block.2.map goldValue) ∈
        blocks.map (fun pair => (pair.1.map goldValue,pair.2.map goldValue)) := List.mem_map.mpr ⟨block,member,rfl⟩
    rw [meaning] at mapped
    obtain ⟨row,same⟩ := List.mem_ofFn.mp mapped
    have lengths := congrArg (fun pair : List Goldilocks × List Goldilocks => (pair.1.length,pair.2.length)) same
    simpa only [List.length_map,List.length_ofFn,Prod.mk.injEq] using lengths.symm
  have lengths := flatten_length blocks width sizes
  rw [count] at lengths
  let zero : NativeGoldMatrix.Matrix := ⟨width,blocks.flatMap Prod.fst⟩
  let one : NativeGoldMatrix.Matrix := ⟨width,blocks.flatMap Prod.snd⟩
  have zeroRead : NativeGoldMatrix.checked width (blocks.flatMap Prod.fst) = some zero :=
    (NativeGoldMatrix.checked_iff _ _ _).mpr ⟨positive,squareFits,lengths.1,rfl⟩
  have oneRead : NativeGoldMatrix.checked width (blocks.flatMap Prod.snd) = some one :=
    (NativeGoldMatrix.checked_iff _ _ _).mpr ⟨positive,squareFits,lengths.2,rfl⟩
  have zeroValid : NativeGoldMatrix.validate zero width = true :=
    (NativeGoldMatrix.validate_iff _ _).mpr ⟨positive,rfl,squareFits,lengths.1⟩
  have oneValid : NativeGoldMatrix.validate one width = true :=
    (NativeGoldMatrix.validate_iff _ _).mpr ⟨positive,rfl,squareFits,lengths.2⟩
  have bound : 2*width < 2^64 := small.trans_lt (by decide)
  refine ⟨⟨zero,one⟩,?_,zeroValid,oneValid,?_,?_⟩
  · simp only [challengePair,List.length_ofFn,positive,squareFits,bound,not_true_eq_false,or_self,ite_false,
      computed,Option.bind_some,build,zeroRead,oneRead,Option.map_some]
  · have flattened := congrArg (fun pairs : List (List Goldilocks × List Goldilocks) => pairs.flatMap Prod.fst) meaning
    simpa only [zero,List.map_flatMap,List.flatMap_map,flatMap_ofFn,Function.comp_def] using flattened
  · have flattened := congrArg (fun pairs : List (List Goldilocks × List Goldilocks) => pairs.flatMap Prod.snd) meaning
    simpa only [one,List.map_flatMap,List.flatMap_map,flatMap_ofFn,Function.comp_def] using flattened

/-- At its native interpolation node the challenge selects exactly the
corresponding branch and input lane. -/
theorem coefficients_at_node (width : ℕ) (small : 2 * width ≤ goldilocksModulus)
    (point : GoldWord) (node : Bool × Fin width)
    (atNode : goldValue point = NativePackedInterpolation.consecutive goldilocksModulus small
      (NativePackedInterpolation.nodeIndex node))
    (branch : Bool) (lane : Fin width) :
    coefficients width small point branch lane = if (branch, lane) = node then 1 else 0 := by
  unfold coefficients
  rw [atNode]
  let embedding : Fin (2 * width) ↪ Goldilocks :=
    NativePackedInterpolation.consecutive goldilocksModulus small
  by_cases same : (branch, lane) = node
  · rw [ite_eq_left same, same]
    exact Lagrange.eval_basis_self embedding.injective.injOn (Finset.mem_univ _)
  · rw [ite_eq_right same]
    exact Lagrange.eval_basis_of_ne (fun eq => same (NativePackedInterpolation.nodeIndex_injective eq))
      (Finset.mem_univ _)

/-- These are the exact two row-major matrices computed for node-valued
challenge coordinates, including different selected nodes in each output lane. -/
theorem challenge_at_nodes (width : ℕ) (positive : width ≠ 0)
    (squareFits : width * width < 2 ^ 64) (small : 2 * width ≤ goldilocksModulus)
    (nodes : Fin width → Bool × Fin width)
    (point : Fin width → GoldWord)
    (atNodes : ∀ row, goldValue (point row) =
      NativePackedInterpolation.consecutive goldilocksModulus small (NativePackedInterpolation.nodeIndex (nodes row))) :
    ∃ pair, challengePair (List.ofFn point) = some pair ∧
      NativeGoldMatrix.validate pair.zero width = true ∧ NativeGoldMatrix.validate pair.one width = true ∧
      pair.zero.values.map goldValue = (List.ofFn (fun row =>
        List.ofFn (fun lane : Fin width => if (false, lane) = nodes row then (1 : Goldilocks) else 0))).flatten ∧
      pair.one.values.map goldValue = (List.ofFn (fun row =>
        List.ofFn (fun lane : Fin width => if (true, lane) = nodes row then (1 : Goldilocks) else 0))).flatten := by
  obtain ⟨pair, built, validZero, validOne, zero, one⟩ :=
    challenge_complete width point positive squareFits small
  have rowsAt (row : Fin width) (branch : Bool) :
        coefficients width small (point row) branch =
          fun lane => if (branch, lane) = nodes row then 1 else 0 := by
    funext lane
    exact coefficients_at_node width small (point row) (nodes row) (atNodes row) branch lane
  exact ⟨pair, built, validZero, validOne, by simpa only [rowsAt] using zero,
    by simpa only [rowsAt] using one⟩

/-- Each assignment of interpolation nodes to rows has a canonical raw-word
representative accepted by the native matrix constructor. -/
theorem challenge_realizes_nodes (width : ℕ) (positive : width ≠ 0)
    (squareFits : width * width < 2 ^ 64) (small : 2 * width ≤ goldilocksModulus)
    (nodes : Fin width → Bool × Fin width) :
    ∃ (point : Fin width → GoldWord) (pair : Pair),
      (∀ row, (point row).val = (NativePackedInterpolation.nodeIndex (nodes row)).val) ∧
      challengePair (List.ofFn point) = some pair ∧
      NativeGoldMatrix.validate pair.zero width = true ∧
      NativeGoldMatrix.validate pair.one width = true ∧
      pair.zero.values.map goldValue = (List.ofFn (fun row =>
        List.ofFn (fun lane : Fin width => if (false, lane) = nodes row then (1 : Goldilocks) else 0))).flatten ∧
      pair.one.values.map goldValue = (List.ofFn (fun row =>
        List.ofFn (fun lane : Fin width => if (true, lane) = nodes row then (1 : Goldilocks) else 0))).flatten := by
  have modulusFits : goldilocksModulus < 2 ^ 64 := by decide
  let point (row : Fin width) : GoldWord :=
    ⟨(NativePackedInterpolation.nodeIndex (nodes row)).val,
      ((NativePackedInterpolation.nodeIndex (nodes row)).isLt.trans_le small).trans modulusFits⟩
  have atNodes (row : Fin width) : goldValue (point row) =
      NativePackedInterpolation.consecutive goldilocksModulus small
        (NativePackedInterpolation.nodeIndex (nodes row)) := rfl
  obtain ⟨pair, built, zero, one, zeroValues, oneValues⟩ :=
    challenge_at_nodes width positive squareFits small nodes point atNodes
  exact ⟨point, pair, fun _ => rfl, built, zero, one, zeroValues, oneValues⟩

private theorem value_of_flattened_rows (width : ℕ) (matrix : NativeGoldMatrix.Matrix)
    (valid : NativeGoldMatrix.validate matrix width = true) (entries : Fin width → Fin width → Goldilocks)
    (values : matrix.values.map goldValue = (List.ofFn (fun row => List.ofFn (entries row))).flatten)
    (row lane : Fin width) :
    NativeGoldMatrixWeights.value width matrix row lane = entries row lane := by
  have bound : row.val * width + lane.val < matrix.values.length := by
    rw [(NativeGoldMatrix.validate_iff matrix width).mp valid |>.2.2.2]
    exact NativeGoldMatrixMeaning.address_bound width row lane
  have atEntry := congrArg (fun values : List Goldilocks => values[row.val * width + lane.val]?) values
  rw [NativeGoldWeightLayout.blocks_get _ (fun _ => List.length_ofFn) row lane] at atEntry
  have laneBound : lane.val < (List.ofFn (entries row)).length := by
    rw [List.length_ofFn]
    exact lane.isLt
  simp only [List.getElem?_map, List.getElem?_eq_getElem bound, Option.map_some,
    List.getElem?_eq_getElem laneBound, List.getElem_ofFn, Option.some.injEq] at atEntry
  simpa only [NativeGoldMatrixWeights.value, List.getElem?_eq_getElem bound, Option.getD_some] using atEntry

/-- The actual validated row-major matrices implement the Lagrange
weights at every raw challenge word. -/
theorem pairValue_coefficients (width : ℕ) (positive : width ≠ 0)
    (squareFits : width * width < 2 ^ 64) (small : 2 * width ≤ goldilocksModulus)
    (point : Fin width → GoldWord) (pair : Pair)
    (built : challengePair (List.ofFn point) = some pair) (branch : Bool) (row lane : Fin width) :
    NativeGoldPackedMeaning.pairValue width pair branch row lane =
      coefficients width small (point row) branch lane := by
  obtain ⟨actual, actualBuilt, zero, one, zeroValues, oneValues⟩ :=
    challenge_complete width point positive squareFits small
  have same := Option.some.inj (built.symm.trans actualBuilt)
  subst pair
  cases branch
  · exact value_of_flattened_rows width actual.zero zero _ zeroValues row lane
  · exact value_of_flattened_rows width actual.one one _ oneValues row lane

/-- The native field projection reads exactly the selected branch and lane. -/
theorem pairValue_realizes_nodes (width : ℕ) (positive : width ≠ 0)
    (squareFits : width * width < 2 ^ 64) (small : 2 * width ≤ goldilocksModulus)
    (nodes : Fin width → Bool × Fin width) :
    ∃ (point : Fin width → GoldWord) (pair : Pair),
      challengePair (List.ofFn point) = some pair ∧
      NativeGoldMatrix.validate pair.zero width = true ∧
      NativeGoldMatrix.validate pair.one width = true ∧
      ∀ branch row lane, NativeGoldPackedMeaning.pairValue width pair branch row lane =
        if (branch, lane) = nodes row then 1 else 0 := by
  obtain ⟨point, pair, _, built, zero, one, zeroValues, oneValues⟩ :=
    challenge_realizes_nodes width positive squareFits small nodes
  refine ⟨point, pair, built, zero, one, ?_⟩
  intro branch row lane
  cases branch
  · exact value_of_flattened_rows width pair.zero zero _ zeroValues row lane
  · exact value_of_flattened_rows width pair.one one _ oneValues row lane

/-- Applying the native constructor in query order realizes every selector
query on the original Boolean cell and input lane. -/
theorem realizes_selector_query (width : ℕ) (positive : width ≠ 0)
    (squareFits : width * width < 2 ^ 64) (small : 2 * width ≤ goldilocksModulus)
    {n : ℕ} (cell : MatrixFold.Cube n) (lane : Fin width) :
    ∃ (points : List (List GoldWord)) (pairs : List Pair),
      points.mapM challengePair = some pairs ∧
      (∀ pair ∈ pairs, NativeGoldMatrix.validate pair.zero width = true ∧
        NativeGoldMatrix.validate pair.one width = true) ∧
      pairs.map (NativeGoldPackedMeaning.pairValue width) =
        (PackedSumcheckSubclaim.Query.selectorQuery (F := Goldilocks) cell lane).toList := by
  induction n with
  | zero => exact ⟨[], [], rfl, by simp, rfl⟩
  | succ n ih =>
    rcases cell with ⟨branch, suffix⟩
    obtain ⟨points, pairs, builtTail, validTail, tailValue⟩ := ih suffix
    obtain ⟨point, pair, built, zero, one, entries⟩ :=
      pairValue_realizes_nodes width positive squareFits small (fun _ => (branch, lane))
    have firstValue : NativeGoldPackedMeaning.pairValue width pair =
        PackedSumcheckSubclaim.Query.selectorPair branch lane := by
      funext bit row column
      simpa only [PackedSumcheckSubclaim.Query.selectorPair, Prod.mk.injEq] using
        entries bit row column
    refine ⟨List.ofFn point :: points, pair :: pairs, ?_, ?_, ?_⟩
    · simp [List.mapM_cons, built, builtTail]
    · intro candidate member
      rcases List.mem_cons.mp member with rfl | member
      · exact ⟨zero, one⟩
      · exact validTail candidate member
    · change NativeGoldPackedMeaning.pairValue width pair ::
        pairs.map (NativeGoldPackedMeaning.pairValue width) = _
      rw [firstValue, tailValue]
      rfl

/-- No proper span can contain every weight produced by the native
constructors. The witness uses a validated, ordered selector query. -/
theorem exists_native_selector_outside (width : ℕ) (positive : width ≠ 0)
    (squareFits : width * width < 2 ^ 64) (small : 2 * width ≤ goldilocksModulus)
    {n : ℕ} (row : Fin width)
    (earlier : Submodule Goldilocks ((MatrixFold.Cube (n + 1) × Fin width) → Goldilocks))
    (proper : earlier ≠ ⊤) :
    ∃ (target : MatrixFold.Cube (n + 1) × Fin width)
      (points : List (List GoldWord)) (pairs : List Pair),
      points.mapM challengePair = some pairs ∧
      (∀ pair ∈ pairs, NativeGoldMatrix.validate pair.zero width = true ∧
        NativeGoldMatrix.validate pair.one width = true) ∧
      let query := PackedSumcheckSubclaim.Query.selectorQuery (F := Goldilocks) target.1 target.2
      pairs.map (NativeGoldPackedMeaning.pairValue width) = query.toList ∧
      (fun cell : MatrixFold.Cube (n + 1) × Fin width =>
        MatrixFold.weight query.toList (query.cubeEquiv cell.1) row cell.2) ∉ earlier := by
  let weight (target cell : MatrixFold.Cube (n + 1) × Fin width) :=
    let query := PackedSumcheckSubclaim.Query.selectorQuery (F := Goldilocks) target.1 target.2
    MatrixFold.weight query.toList (query.cubeEquiv cell.1) row cell.2
  have full : Submodule.span Goldilocks (Set.range weight) = ⊤ :=
    PackedSumcheckSubclaim.Query.span_selector_weights row
  have outside : ∃ target, weight target ∉ earlier := by
    by_contra contains
    apply proper
    apply top_unique
    rw [← full]
    apply Submodule.span_le.mpr
    rintro _ ⟨target, rfl⟩
    exact Classical.not_not.mp (fun absent => contains ⟨target, absent⟩)
  obtain ⟨target, outside⟩ := outside
  obtain ⟨points, pairs, built, valid, projects⟩ :=
    realizes_selector_query width positive squareFits small target.1 target.2
  exact ⟨target, points, pairs, built, valid, projects, outside⟩

/-- A nonzero array of residual values on the native interpolation nodes
can vanish at at most one fewer field point than the node count. -/
theorem interpolation_residual_card (width : ℕ) (small : 2 * width ≤ goldilocksModulus)
    (residual : Fin (2 * width) → Goldilocks)
    (witness : ∃ node, residual node ≠ 0) :
    ((Finset.univ : Finset Goldilocks).filter (fun point =>
      (Lagrange.interpolate Finset.univ
        (NativePackedInterpolation.consecutive goldilocksModulus small) residual).eval point = 0)).card
      ≤ 2 * width - 1 := by
  let nodes : Fin (2 * width) ↪ Goldilocks :=
    NativePackedInterpolation.consecutive goldilocksModulus small
  let polynomial := Lagrange.interpolate Finset.univ nodes residual
  change ((Finset.univ : Finset Goldilocks).filter (fun point => polynomial.eval point = 0)).card ≤ _
  obtain ⟨node, nonzero⟩ := witness
  have evaluated : polynomial.eval (nodes node) = residual node :=
    Lagrange.eval_interpolate_at_node residual nodes.injective.injOn (Finset.mem_univ node)
  have polynomialNonzero : polynomial ≠ 0 := by
    intro zero
    exact nonzero (evaluated.symm.trans (by simp [zero]))
  have degree : polynomial.natDegree ≤ 2 * width - 1 := by
    unfold polynomial
    rw [Lagrange.interpolate_apply]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro index member
    apply (Polynomial.natDegree_C_mul_le _ _).trans
    rw [Lagrange.natDegree_basis nodes.injective.injOn member, Finset.card_univ, Fintype.card_fin]
  apply (Polynomial.card_le_degree_of_subset_roots (p := polynomial) ?_).trans degree
  intro point member
  have zero : polynomial.eval point = 0 := by
    rw [Finset.mem_val, Finset.mem_filter] at member
    exact member.2
  exact (Polynomial.mem_roots polynomialNonzero).mpr zero

/-- Counting raw u64 challenges allows both lazy representatives of each
Goldilocks value. -/
theorem interpolation_residual_raw_card (width : ℕ)
    (small : 2 * width ≤ goldilocksModulus)
    (residual : Fin (2 * width) → Goldilocks)
    (witness : ∃ node, residual node ≠ 0) :
    ((Finset.univ : Finset GoldWord).filter (fun word =>
      (Lagrange.interpolate Finset.univ
        (NativePackedInterpolation.consecutive goldilocksModulus small) residual).eval
        (goldValue word) = 0)).card ≤ (2 * width - 1) * 2 := by
  let polynomial := Lagrange.interpolate Finset.univ
    (NativePackedInterpolation.consecutive goldilocksModulus small) residual
  let roots := (Finset.univ : Finset Goldilocks).filter (fun point => polynomial.eval point = 0)
  let encode (word : GoldWord) : Goldilocks × Bool :=
    (goldValue word, decide (goldilocksModulus ≤ word.val))
  have injective : Function.Injective encode := by
    intro left right equal
    have field : goldValue left = goldValue right := congrArg Prod.fst equal
    have high : decide (goldilocksModulus ≤ left.val) =
        decide (goldilocksModulus ≤ right.val) := congrArg Prod.snd equal
    have canonical := (NativeFieldRepresentation.goldValue_eq_iff left right).mp field
    apply Fin.ext
    by_cases leftHigh : goldilocksModulus ≤ left.val
    · have rightHigh : goldilocksModulus ≤ right.val := by simpa [leftHigh] using high.symm
      simp only [NativeFieldRepresentation.goldCanonical, ite_eq_left leftHigh, ite_eq_left rightHigh] at canonical
      omega
    · have rightLow : ¬ goldilocksModulus ≤ right.val := by simpa [leftHigh] using high.symm
      simpa only [NativeFieldRepresentation.goldCanonical, ite_eq_right leftHigh, ite_eq_right rightLow] using canonical
  have count : ((Finset.univ : Finset GoldWord).filter
      (fun word => polynomial.eval (goldValue word) = 0)).card ≤
      (roots ×ˢ (Finset.univ : Finset Bool)).card := by
    refine Finset.card_le_card_of_injOn encode (fun word member => ?_) injective.injOn
    change word ∈ (Finset.univ : Finset GoldWord).filter _ at member
    rw [Finset.mem_filter] at member
    change encode word ∈ roots ×ˢ (Finset.univ : Finset Bool)
    rw [Finset.mem_product]
    refine ⟨?_, Finset.mem_univ _⟩
    change goldValue word ∈ roots
    change goldValue word ∈ (Finset.univ : Finset Goldilocks).filter (fun point => polynomial.eval point = 0)
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, member.2⟩
  rw [Finset.card_product, Finset.card_univ, Fintype.card_bool] at count
  exact count.trans (Nat.mul_le_mul_right 2 (interpolation_residual_card width small residual witness))

/-- A nonzero difference on the native branch/lane entries survives a
fresh row challenge except at the bounded set of interpolation roots. -/
theorem weighted_residual_raw_card (width : ℕ)
    (small : 2 * width ≤ goldilocksModulus)
    (difference : Bool × Fin width → Goldilocks)
    (witness : ∃ entry, difference entry ≠ 0) :
    ((Finset.univ : Finset GoldWord).filter (fun word =>
      (∑ entry : Bool × Fin width,
        difference entry * coefficients width small word entry.1 entry.2) = 0)).card
      ≤ (2 * width - 1) * 2 := by
  let index : (Bool × Fin width) ≃ Fin (2 * width) :=
    Equiv.ofBijective NativePackedInterpolation.nodeIndex
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨NativePackedInterpolation.nodeIndex_injective, by simp⟩)
  let residual := difference ∘ index.symm
  obtain ⟨entry, nonzero⟩ := witness
  have residualNonzero : ∃ node, residual node ≠ 0 := by
    exact ⟨index entry, by simpa [residual] using nonzero⟩
  have evaluation (word : GoldWord) :
      (Lagrange.interpolate Finset.univ
        (NativePackedInterpolation.consecutive goldilocksModulus small) residual).eval (goldValue word) =
      ∑ entry : Bool × Fin width,
        difference entry * coefficients width small word entry.1 entry.2 := by
    simp only [Lagrange.interpolate_apply, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
    rw [← index.sum_comp]
    apply Finset.sum_congr rfl
    intro i _
    have entryResidual : residual (index i) = difference i := by simp [residual]
    rw [entryResidual]
    rfl
  simpa only [evaluation] using interpolation_residual_raw_card width small residual residualNonzero

/-- A fixed little-endian prefix leaves an injective progression of raw
words indexed by the remaining bytes. The same absolute root count applies
on this conditional sample space. -/
theorem weighted_residual_suffix_card (width prefixBytes suffixBytes lowPart : ℕ)
    (small : 2 * width ≤ goldilocksModulus)
    (fits : ∀ suffix : Fin (256 ^ suffixBytes),
      lowPart + 256 ^ prefixBytes * suffix.val < 2 ^ 64)
    (difference : Bool × Fin width → Goldilocks)
    (witness : ∃ entry, difference entry ≠ 0) :
    ((Finset.univ : Finset (Fin (256 ^ suffixBytes))).filter (fun suffix =>
      (∑ entry : Bool × Fin width, difference entry *
        coefficients width small ⟨lowPart + 256 ^ prefixBytes * suffix.val, fits suffix⟩
          entry.1 entry.2) = 0)).card ≤ (2 * width - 1) * 2 := by
  let word (suffix : Fin (256 ^ suffixBytes)) : GoldWord :=
    ⟨lowPart + 256 ^ prefixBytes * suffix.val, fits suffix⟩
  have injective : Function.Injective word := by
    intro left right equal
    have raw : lowPart + 256 ^ prefixBytes * left.val =
        lowPart + 256 ^ prefixBytes * right.val := congrArg Fin.val equal
    apply Fin.ext
    exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) (Nat.add_left_cancel raw)
  have count : ((Finset.univ : Finset (Fin (256 ^ suffixBytes))).filter (fun suffix =>
      (∑ entry : Bool × Fin width, difference entry *
        coefficients width small (word suffix) entry.1 entry.2) = 0)).card ≤
      ((Finset.univ : Finset GoldWord).filter (fun value =>
        (∑ entry : Bool × Fin width, difference entry *
          coefficients width small value entry.1 entry.2) = 0)).card := by
    refine Finset.card_le_card_of_injOn word (fun suffix member => ?_) injective.injOn
    rw [Finset.mem_coe, Finset.mem_filter] at member ⊢
    exact ⟨Finset.mem_univ _, member.2⟩
  exact count.trans (weighted_residual_raw_card width small difference witness)

/-- Count erasure of the selected nonzero rows, leaving the remaining
raw challenge words unrestricted. -/
theorem weighted_residual_selected_card (width count : ℕ)
    (small : 2 * width ≤ goldilocksModulus) (selected : Finset (Fin count))
    (difference : Fin count → Bool × Fin width → Goldilocks)
    (witness : ∀ row ∈ selected, ∃ entry, difference row entry ≠ 0) :
    ((Finset.univ : Finset (Fin count → GoldWord)).filter (fun words =>
      ∀ row ∈ selected, (∑ entry : Bool × Fin width,
        difference row entry * coefficients width small (words row) entry.1 entry.2) = 0)).card
      ≤ ((2 * width - 1) * 2) ^ selected.card * (2 ^ 64) ^ (count - selected.card) := by
  let bad (row : Fin count) := if row ∈ selected then
    (Finset.univ : Finset GoldWord).filter (fun word =>
      (∑ entry : Bool × Fin width,
        difference row entry * coefficients width small word entry.1 entry.2) = 0)
    else Finset.univ
  have product : ((Finset.univ : Finset (Fin count → GoldWord)).filter (fun words =>
      ∀ row ∈ selected, (∑ entry : Bool × Fin width,
        difference row entry * coefficients width small (words row) entry.1 entry.2) = 0)) =
      Fintype.piFinset bad := by
    ext words
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    apply forall_congr'
    intro row
    by_cases member : row ∈ selected <;> simp [bad, member]
  rw [product, Fintype.card_piFinset]
  calc
    ∏ row, (bad row).card ≤ ∏ row : Fin count,
        if row ∈ selected then (2 * width - 1) * 2 else 2 ^ 64 := by
      apply Finset.prod_le_prod
      intro row _
      by_cases member : row ∈ selected
      · simpa only [bad, ite_eq_left member] using
          weighted_residual_raw_card width small (difference row) (witness row member)
      · simp [bad, member, Finset.card_univ, Fintype.card_fin]
    _ = ((2 * width - 1) * 2) ^ selected.card * (2 ^ 64) ^ (count - selected.card) := by
      rw [Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.sdiff_eq_filter]
      simp [Finset.card_sdiff]

/-- For a fixed nonzero residual in every row, the complete raw challenge
vectors that erase all rows form a product of the one-row root sets. -/
theorem weighted_residual_vector_card (width count : ℕ)
    (small : 2 * width ≤ goldilocksModulus)
    (difference : Fin count → Bool × Fin width → Goldilocks)
    (witness : ∀ row, ∃ entry, difference row entry ≠ 0) :
    ((Finset.univ : Finset (Fin count → GoldWord)).filter (fun words =>
      ∀ row, (∑ entry : Bool × Fin width,
        difference row entry * coefficients width small (words row) entry.1 entry.2) = 0)).card
      ≤ ((2 * width - 1) * 2) ^ count := by
  simpa only [Finset.mem_univ, true_implies, Finset.card_univ, Fintype.card_fin, Nat.sub_self,
    pow_zero, mul_one] using
    weighted_residual_selected_card width count small Finset.univ difference (fun row _ => witness row)

open scoped Classical in
/-- Bound the raw vectors whose constructed matrix pair erases a fixed
nonzero residual in each selected output row. -/
theorem native_residual_selected_card (width : ℕ) (positive : width ≠ 0)
    (squareFits : width * width < 2 ^ 64) (small : 2 * width ≤ goldilocksModulus)
    (selected : Finset (Fin width)) (difference : Fin width → Bool × Fin width → Goldilocks)
    (witness : ∀ row ∈ selected, ∃ entry, difference row entry ≠ 0) :
    ((Finset.univ : Finset (Fin width → GoldWord)).filter (fun words =>
      ∃ pair, challengePair (List.ofFn words) = some pair ∧
        ∀ row ∈ selected, (∑ entry : Bool × Fin width, difference row entry *
          NativeGoldPackedMeaning.pairValue width pair entry.1 row entry.2) = 0)).card
      ≤ ((2 * width - 1) * 2) ^ selected.card * (2 ^ 64) ^ (width - selected.card) := by
  classical
  calc
    _ ≤ ((Finset.univ : Finset (Fin width → GoldWord)).filter (fun words =>
      ∀ row ∈ selected, (∑ entry : Bool × Fin width,
        difference row entry * coefficients width small (words row) entry.1 entry.2) = 0)).card := by
      apply Finset.card_le_card
      intro words member
      rw [Finset.mem_filter] at member ⊢
      obtain ⟨_, pair, built, erases⟩ := member
      refine ⟨Finset.mem_univ _, fun row selectedRow => ?_⟩
      simpa only [pairValue_coefficients width positive squareFits small words pair built]
        using erases row selectedRow
    _ ≤ _ := weighted_residual_selected_card width width small selected difference witness

open scoped Classical in
/-- Three fixed nonzero rows at width four give a bad fraction at most
`2⁻¹⁸⁰` out of the `2²⁵⁶` raw vectors. -/
theorem native_width_four_residual_card (selected : Finset (Fin 4))
    (difference : Fin 4 → Bool × Fin 4 → Goldilocks) (three : 3 ≤ selected.card)
    (witness : ∀ row ∈ selected, ∃ entry, difference row entry ≠ 0) :
    ((Finset.univ : Finset (Fin 4 → GoldWord)).filter (fun words =>
      ∃ pair, challengePair (List.ofFn words) = some pair ∧
        ∀ row ∈ selected, (∑ entry : Bool × Fin 4, difference row entry *
          NativeGoldPackedMeaning.pairValue 4 pair entry.1 row entry.2) = 0)).card
      ≤ 2 ^ 76 := by
  apply (native_residual_selected_card 4 (by decide) (by decide) (by decide)
    selected difference witness).trans
  have atMost : selected.card ≤ 4 := by
    simpa using Finset.card_le_card (Finset.subset_univ selected)
  have cases : selected.card = 3 ∨ selected.card = 4 := by omega
  rcases cases with size | size <;> rw [size] <;> decide

open scoped Classical in
/-- A nonzero child coordinate in a fixed table gives a common nonzero
residual for all output rows of its parent under the native fold. -/
theorem native_fold_residual_card {n : ℕ} (width : ℕ) (positive : width ≠ 0)
    (squareFits : width * width < 2 ^ 64) (small : 2 * width ≤ goldilocksModulus)
    (difference : MatrixFold.Cube (n + 1) → Fin width → Goldilocks)
    (cell : MatrixFold.Cube n) (branch : Bool) (lane : Fin width)
    (nonzero : difference (branch, cell) lane ≠ 0) :
    ((Finset.univ : Finset (Fin width → GoldWord)).filter (fun words =>
      ∃ pair, challengePair (List.ofFn words) = some pair ∧
        MatrixFold.foldFirst (NativeGoldPackedMeaning.pairValue width pair) difference cell = 0)).card
      ≤ ((2 * width - 1) * 2) ^ width := by
  classical
  let residual (_ : Fin width) (entry : Bool × Fin width) := difference (entry.1, cell) entry.2
  have count := native_residual_selected_card width positive squareFits small
    Finset.univ residual (fun _ _ => ⟨(branch, lane), nonzero⟩)
  have bound := Finset.card_le_card (s := (Finset.univ : Finset (Fin width → GoldWord)).filter
    (fun words => ∃ pair, challengePair (List.ofFn words) = some pair ∧
      MatrixFold.foldFirst (NativeGoldPackedMeaning.pairValue width pair) difference cell = 0))
    (t := (Finset.univ : Finset (Fin width → GoldWord)).filter (fun words =>
      ∃ pair, challengePair (List.ofFn words) = some pair ∧
        ∀ row ∈ (Finset.univ : Finset (Fin width)), (∑ entry : Bool × Fin width, residual row entry *
          NativeGoldPackedMeaning.pairValue width pair entry.1 row entry.2) = 0)) (by
    intro words member
    rw [Finset.mem_filter] at member ⊢
    obtain ⟨inUniverse, pair, built, erased⟩ := member
    constructor
    · exact inUniverse
    refine ⟨pair, built, ?_⟩
    intro row _
    have atRow := congrFun erased row
    simpa only [MatrixFold.foldFirst, Finset.sum_apply, Matrix.mulVec, dotProduct,
      Pi.zero_apply, Fintype.sum_prod_type, residual, mul_comm] using atRow)
  exact bound.trans (by simpa only [Finset.card_univ, Fintype.card_fin, Nat.sub_self, pow_zero, mul_one] using count)

open scoped Classical in
/-- A nonzero fixed table can fold to the zero table only if the fold
erases the parent of one fixed nonzero coordinate. -/
theorem native_fold_zero_card {n : ℕ} (width : ℕ) (positive : width ≠ 0)
    (squareFits : width * width < 2 ^ 64) (small : 2 * width ≤ goldilocksModulus)
    (difference : MatrixFold.Cube (n + 1) → Fin width → Goldilocks)
    (nonzero : difference ≠ 0) :
    ((Finset.univ : Finset (Fin width → GoldWord)).filter (fun words =>
      ∃ pair, challengePair (List.ofFn words) = some pair ∧
        MatrixFold.foldFirst (NativeGoldPackedMeaning.pairValue width pair) difference = 0)).card
      ≤ ((2 * width - 1) * 2) ^ width := by
  classical
  have coordinate : ∃ cell lane, difference cell lane ≠ 0 := by
    by_contra absent
    push Not at absent
    exact nonzero (funext fun cell => funext fun lane => absent cell lane)
  obtain ⟨⟨branch, parent⟩, lane, differs⟩ := coordinate
  apply le_trans ?_ (native_fold_residual_card width positive squareFits small
    difference parent branch lane differs)
  apply Finset.card_le_card
  intro words member
  rw [Finset.mem_filter] at member ⊢
  obtain ⟨inUniverse, pair, built, erased⟩ := member
  exact ⟨inUniverse, pair, built, congrFun erased parent⟩

open scoped Classical in
/-- Sum conditional bad counts over equiprobable prefixes. Each prefix can
choose a different residual before the fresh draw. -/
theorem card_prefix_draw_le {Prefix Draw : Type} [Fintype Prefix] [Fintype Draw]
    (bad : Prefix → Draw → Prop) (bound : ℕ)
    (perPrefix : ∀ prior, ((Finset.univ : Finset Draw).filter (bad prior)).card ≤ bound) :
    ((Finset.univ : Finset (Prefix × Draw)).filter (fun sample => bad sample.1 sample.2)).card
      ≤ Fintype.card Prefix * bound := by
  classical
  let fibers (prior : Prefix) := (Finset.univ : Finset Draw).filter (bad prior)
  let encode (sample : Prefix × Draw) : Σ _ : Prefix, Draw := ⟨sample.1, sample.2⟩
  have injective : Function.Injective encode := by
    intro left right equal
    exact congrArg (fun sample : Σ _ : Prefix, Draw => (sample.1, sample.2)) equal
  calc
    _ ≤ (Finset.univ.sigma fibers).card := by
      refine Finset.card_le_card_of_injOn encode (fun sample member => ?_) injective.injOn
      change sample ∈ (Finset.univ : Finset (Prefix × Draw)).filter _ at member
      rw [Finset.mem_filter] at member
      change encode sample ∈ Finset.univ.sigma fibers
      rw [Finset.mem_sigma]
      refine ⟨Finset.mem_univ _, ?_⟩
      change sample.2 ∈ (Finset.univ : Finset Draw).filter (bad sample.1)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, member.2⟩
    _ = ∑ prior, (fibers prior).card := Finset.card_sigma _ _
    _ ≤ ∑ _ : Prefix, bound := Finset.sum_le_sum fun prior _ => perPrefix prior
    _ = _ := by simp

open scoped Classical in
/-- One round can erase a nonzero table chosen by an arbitrary function of
the prefix, with the same uniform fresh-draw rate as for a fixed table. -/
theorem native_adaptive_round_card {Prefix : Type} [Fintype Prefix] {n : ℕ}
    (width : ℕ) (positive : width ≠ 0)
    (squareFits : width * width < 2 ^ 64) (small : 2 * width ≤ goldilocksModulus)
    (incoming : Prefix → MatrixFold.Cube (n + 1) → Fin width → Goldilocks) :
    (@Finset.filter (Prefix × (Fin width → GoldWord)) (fun sample =>
      incoming sample.1 ≠ 0 ∧ ∃ pair, challengePair (List.ofFn sample.2) = some pair ∧
        MatrixFold.foldFirst (NativeGoldPackedMeaning.pairValue width pair) (incoming sample.1) = 0)
      (fun _ => Classical.propDecidable _) Finset.univ).card
      ≤ Fintype.card Prefix * ((2 * width - 1) * 2) ^ width := by
  classical
  let bad (prior : Prefix) (words : Fin width → GoldWord) := incoming prior ≠ 0 ∧
    ∃ pair, challengePair (List.ofFn words) = some pair ∧
      MatrixFold.foldFirst (NativeGoldPackedMeaning.pairValue width pair) (incoming prior) = 0
  have perPrefix (prior : Prefix) :
      (@Finset.filter _ (bad prior) (fun words => Classical.propDecidable (bad prior words))
        (Finset.univ : Finset (Fin width → GoldWord))).card ≤ ((2 * width - 1) * 2) ^ width := by
    let _ : DecidablePred (bad prior) := fun words => Classical.propDecidable (bad prior words)
    by_cases nonzero : incoming prior ≠ 0
    · apply le_trans ?_ (native_fold_zero_card width positive squareFits small (incoming prior) nonzero)
      apply Finset.card_le_card
      intro words member
      rw [Finset.mem_filter] at member ⊢
      exact ⟨member.1, member.2.2⟩
    · have empty : ∀ words, ¬ bad prior words := fun _ h => nonzero h.1
      simp only [Finset.filter_false_of_mem (fun words _ => empty words), Finset.card_empty, Nat.zero_le]
  exact card_prefix_draw_le bad _ perPrefix

end
end FormalProof4FHE.HasteBoots.NativeGoldPackedChallengePair
