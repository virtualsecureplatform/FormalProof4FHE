module
public import FormalProof4FHE.HasteBoots.NativeGoldPackedExpression
public import FormalProof4FHE.HasteBoots.PackedZeroTerminal
@[expose] public section

/-! The original raw term/index arrays determine a finite sum-of-products
expression. Typed indices are checked getters into those arrays; their wire
reconstruction preserves order and repetitions. Factor values are getters
into the actual checked received vectors, with no default value. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldPackedExpressionMeaning
open NativeGoldPackedShape (Shape Term Admitted)
open NativeGoldPackedZeroWire (Row)
open NativeFieldRepresentation (GoldWord goldValue)
open NativeUsizeMessage (Usize)
open NativeFields (Goldilocks)
open NativeGoldPackedExpression (read product applyTerm terms evaluate)
open scoped BigOperators

abbrev TermIndex (shape : Shape) := Fin shape.terms.val.length
def nativeTerm (shape : Shape) (term : TermIndex shape) : Term := shape.terms.val.get term
def arity (shape : Shape) (term : TermIndex shape) : ℕ := (nativeTerm shape term).2.val.length
def coefficient (shape : Shape) (term : TermIndex shape) : Goldilocks := goldValue (nativeTerm shape term).1

def factorIndex (shape : Shape) (admitted : Admitted shape) (term : TermIndex shape) :
    Fin (arity shape term) → Fin shape.numFactors.val :=
  fun position =>
    let index := (nativeTerm shape term).2.val.get position
    ⟨index.val,(admitted.2.2.2.2.1 (nativeTerm shape term) (List.get_mem _ _)).2 index (List.get_mem _ _)⟩

def wireIndex (count : Usize) (index : Fin count.val) : Usize := ⟨index.val,index.isLt.trans count.isLt⟩

theorem indices_wire (shape : Shape) (admitted : Admitted shape) (term : TermIndex shape) :
    (List.ofFn (factorIndex shape admitted term)).map (wireIndex shape.numFactors) = (nativeTerm shape term).2.val := by
  rw [List.map_ofFn]
  apply List.ext_getElem (by simp only [List.length_ofFn,arity])
  intro position inside other
  simp only [List.getElem_ofFn,Function.comp_def,factorIndex,wireIndex]
  apply Fin.ext
  exact congrArg (fun value : Usize => value.val)
    (List.get_eq_getElem (l := (nativeTerm shape term).2.val) (i := ⟨position,other⟩))

def factorWord (shape : Shape) (factors : List Row) (count : factors.length = shape.numFactors.val)
    (widths : ∀ row ∈ factors, row.val.length = shape.width.val) : Fin shape.numFactors.val → Fin shape.width.val → GoldWord :=
  fun factor lane =>
    let row := factors[factor.val]'(by rw [count]; exact factor.isLt)
    row.val[lane.val]'(by rw [widths row (List.getElem_mem _)]; exact lane.isLt)

theorem read_factor (shape : Shape) (factors : List Row) (count : factors.length = shape.numFactors.val)
    (widths : ∀ row ∈ factors, row.val.length = shape.width.val) (factor : Fin shape.numFactors.val) (lane : Fin shape.width.val) :
    read factors (wireIndex shape.numFactors factor) lane.val = some (factorWord shape factors count widths factor lane) := by
  have sourceBound : factor.val < factors.length := by rw [count]; exact factor.isLt
  have laneBound : lane.val < (factors[factor.val]'sourceBound).val.length := by
    rw [widths _ (List.getElem_mem sourceBound)]; exact lane.isLt
  simp only [NativeGoldPackedExpression.read,wireIndex,List.getElem?_eq_getElem sourceBound,Option.bind_some,
    List.getElem?_eq_getElem laneBound,factorWord]

theorem product_typed (shape : Shape) (factors : List Row) (count : factors.length = shape.numFactors.val)
    (widths : ∀ row ∈ factors, row.val.length = shape.width.val) (lane : Fin shape.width.val)
    (indices : List (Fin shape.numFactors.val)) (current : GoldWord) :
    (product factors lane.val (indices.map (wireIndex shape.numFactors)) current).map goldValue =
      some (goldValue current*(indices.map (fun factor => goldValue (factorWord shape factors count widths factor lane))).prod) := by
  induction indices generalizing current with
  | nil => simp only [List.map_nil,product,Option.map_some,List.prod_nil,mul_one]
  | cons factor rest ih =>
      have later := ih (NativeGoldArithmetic.mul current (factorWord shape factors count widths factor lane))
      simpa only [List.map_cons,product,read_factor shape factors count widths factor lane,Option.bind_some,
        NativeGoldArithmetic.mul_value,List.prod_cons,mul_assoc] using later

def termExpression (shape : Shape) (admitted : Admitted shape) (factors : List Row) (count : factors.length = shape.numFactors.val)
    (widths : ∀ row ∈ factors, row.val.length = shape.width.val) (term : TermIndex shape) (lane : Fin shape.width.val) : Goldilocks :=
  coefficient shape term * ∏ position, goldValue (factorWord shape factors count widths (factorIndex shape admitted term position) lane)

def expression (shape : Shape) (admitted : Admitted shape) (factors : List Row) (count : factors.length = shape.numFactors.val)
    (widths : ∀ row ∈ factors, row.val.length = shape.width.val) (lane : Fin shape.width.val) : Goldilocks :=
  PackedSumcheckRound.expression (arity shape) (coefficient shape) (factorIndex shape admitted)
    (fun factor => goldValue (factorWord shape factors count widths factor lane))

theorem term_product (shape : Shape) (admitted : Admitted shape) (factors : List Row) (count : factors.length = shape.numFactors.val)
    (widths : ∀ row ∈ factors, row.val.length = shape.width.val) (term : TermIndex shape) (lane : Fin shape.width.val) :
    (product factors lane.val (nativeTerm shape term).2.val (nativeTerm shape term).1).map goldValue =
      some (termExpression shape admitted factors count widths term lane) := by
  have actual := product_typed shape factors count widths lane (List.ofFn (factorIndex shape admitted term)) (nativeTerm shape term).1
  rw [indices_wire] at actual
  simpa only [List.map_ofFn,Function.comp_def,List.prod_ofFn,termExpression,coefficient] using actual

theorem applyTerm_at (factors : List Row) (term : Term) (offset : ℕ) (input output : List GoldWord)
    (computed : applyTerm factors term offset input = some output) (position : ℕ) (before after : GoldWord)
    (inputAt : input[position]? = some before) (outputAt : output[position]? = some after) :
    ∃ raw, product factors (offset+position) term.2.val term.1 = some raw ∧
      goldValue after = goldValue before+goldValue raw := by
  induction input generalizing offset output position before after with
  | nil => simp only [List.getElem?_nil] at inputAt; cases inputAt
  | cons head tail ih =>
      obtain ⟨raw,found,mapped⟩ := Option.bind_eq_some_iff.mp computed
      obtain ⟨rest,read,same⟩ := Option.map_eq_some_iff.mp mapped
      cases same
      cases position with
      | zero =>
          have beforeAt := Option.some.inj inputAt
          have afterAt := Option.some.inj outputAt
          subst before
          subst after
          exact ⟨raw,by simpa only [Nat.add_zero] using found,NativeGoldArithmetic.add_value head raw⟩
      | succ position =>
          have next := ih (offset+1) rest read position before after inputAt outputAt
          simpa only [Nat.add_assoc,Nat.add_comm 1] using next

theorem applyTerm_field (shape : Shape) (admitted : Admitted shape) (factors : List Row) (count : factors.length = shape.numFactors.val)
    (widths : ∀ row ∈ factors, row.val.length = shape.width.val) (term : TermIndex shape)
    (input output : List GoldWord) (inputSize : input.length = shape.width.val)
    (computed : applyTerm factors (nativeTerm shape term) 0 input = some output) :
    ∃ outputSize : output.length = shape.width.val, ∀ lane : Fin shape.width.val,
      goldValue (output[lane.val]'(by rw [outputSize]; exact lane.isLt)) =
        goldValue (input[lane.val]'(by rw [inputSize]; exact lane.isLt)) + termExpression shape admitted factors count widths term lane := by
  have outputSize := (NativeGoldPackedExpression.applyTerm_length factors (nativeTerm shape term) 0 input output computed).trans inputSize
  refine ⟨outputSize,?_⟩
  intro lane
  have inputBound : lane.val < input.length := by rw [inputSize]; exact lane.isLt
  have outputBound : lane.val < output.length := by rw [outputSize]; exact lane.isLt
  obtain ⟨raw,found,meaning⟩ := applyTerm_at factors (nativeTerm shape term) 0 input output computed lane.val
    input[lane.val] output[lane.val] (List.getElem?_eq_getElem inputBound) (List.getElem?_eq_getElem outputBound)
  simp only [Nat.zero_add] at found
  have productMeaning := term_product shape admitted factors count widths term lane
  rw [found,Option.map_some] at productMeaning
  exact meaning.trans (congrArg (fun value => goldValue input[lane.val]+value) (Option.some.inj productMeaning))

theorem terms_field (shape : Shape) (admitted : Admitted shape) (factors : List Row) (count : factors.length = shape.numFactors.val)
    (widths : ∀ row ∈ factors, row.val.length = shape.width.val) (items : List (TermIndex shape))
    (input output : List GoldWord) (inputSize : input.length = shape.width.val)
    (computed : terms factors (items.map (nativeTerm shape)) input = some output) :
    ∃ outputSize : output.length = shape.width.val, ∀ lane : Fin shape.width.val,
      goldValue (output[lane.val]'(by rw [outputSize]; exact lane.isLt)) =
        goldValue (input[lane.val]'(by rw [inputSize]; exact lane.isLt)) +
          (items.map (fun term => termExpression shape admitted factors count widths term lane)).sum := by
  induction items generalizing input with
  | nil =>
      have same := Option.some.inj computed
      subst output
      exact ⟨inputSize,by intro lane; simp only [List.map_nil,List.sum_nil,add_zero]⟩
  | cons term rest ih =>
      obtain ⟨next,applied,later⟩ := Option.bind_eq_some_iff.mp computed
      obtain ⟨nextSize,first⟩ := applyTerm_field shape admitted factors count widths term input next inputSize applied
      obtain ⟨outputSize,tail⟩ := ih next nextSize later
      refine ⟨outputSize,?_⟩
      intro lane
      simpa only [first lane,List.map_cons,List.sum_cons,add_assoc] using tail lane

theorem nativeTerms (shape : Shape) :
    (List.ofFn (fun term : TermIndex shape => term)).map (nativeTerm shape) = shape.terms.val := by
  rw [List.map_ofFn]
  apply List.ext_getElem (by simp only [List.length_ofFn])
  intro position inside other
  simp only [List.getElem_ofFn,Function.comp_def,nativeTerm,List.get_eq_getElem]

theorem evaluate_field (shape : Shape) (admitted : Admitted shape) (factors : List Row) (count : factors.length = shape.numFactors.val)
    (widths : ∀ row ∈ factors, row.val.length = shape.width.val) (output : List GoldWord)
    (computed : evaluate shape factors = some output) :
    ∃ outputSize : output.length = shape.width.val, ∀ lane : Fin shape.width.val,
      goldValue (output[lane.val]'(by rw [outputSize]; exact lane.isLt)) = expression shape admitted factors count widths lane := by
  have loop := (NativeGoldPackedExpression.evaluate_spec shape factors output computed).2.2.2.2
  rw [←nativeTerms shape] at loop
  obtain ⟨size,meaning⟩ := terms_field shape admitted factors count widths (List.ofFn (fun term : TermIndex shape => term))
    (List.replicate shape.width.val 0) output (List.length_replicate ..) loop
  refine ⟨size,?_⟩
  intro lane
  have atLane := meaning lane
  simpa only [List.getElem_replicate,goldValue,Fin.val_zero,Nat.cast_zero,zero_add,List.map_ofFn,Function.comp_def,
    List.sum_ofFn,expression,PackedSumcheckRound.expression,termExpression,coefficient] using atLane

/-- The actual successful raw evaluator derives every finite-expression
parameter and checked getter; no expression or polynomial certificate is input. -/
theorem evaluate_value (shape : Shape) (factors : List Row) (output : List GoldWord)
    (computed : evaluate shape factors = some output) :
    ∃ (admitted : Admitted shape) (count : factors.length = shape.numFactors.val)
      (widths : ∀ row ∈ factors, row.val.length = shape.width.val) (outputSize : output.length = shape.width.val),
      ∀ lane : Fin shape.width.val, goldValue (output[lane.val]'(by rw [outputSize]; exact lane.isLt)) =
        expression shape admitted factors count widths lane := by
  have domain := NativeGoldPackedExpression.evaluate_spec shape factors output computed
  obtain ⟨size,meaning⟩ := evaluate_field shape domain.1 factors domain.2.1 domain.2.2.1 output computed
  exact ⟨domain.1,domain.2.1,domain.2.2.1,size,meaning⟩

/-- Write the field expression directly against the original factor and
term lists. Admissibility makes every default in this view unreachable. -/
def listedTermValue (factors : List Row) (lane : ℕ) (term : Term) : Goldilocks :=
  goldValue term.1 * (term.2.val.map (fun index => goldValue ((read factors index lane).getD 0))).prod

theorem expression_listed (shape : Shape) (admitted : Admitted shape) (factors : List Row)
    (count : factors.length = shape.numFactors.val)
    (widths : ∀ row ∈ factors, row.val.length = shape.width.val) (lane : Fin shape.width.val) :
    expression shape admitted factors count widths lane =
      (shape.terms.val.map (listedTermValue factors lane.val)).sum := by
  rw [← nativeTerms shape, List.map_map, List.map_ofFn, List.sum_ofFn]
  unfold expression PackedSumcheckRound.expression
  apply Finset.sum_congr rfl
  intro term _
  change termExpression shape admitted factors count widths term lane =
    listedTermValue factors lane.val (nativeTerm shape term)
  unfold termExpression listedTermValue coefficient
  rw [← indices_wire shape admitted term, List.map_map, List.map_ofFn, List.prod_ofFn]
  simp only [Function.comp_def, read_factor shape factors count widths, Option.getD_some]

end FormalProof4FHE.HasteBoots.NativeGoldPackedExpressionMeaning
