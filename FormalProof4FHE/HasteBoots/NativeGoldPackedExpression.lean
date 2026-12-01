module
public import FormalProof4FHE.HasteBoots.NativeGoldPackedZeroDimensions
@[expose] public section

/-! Literal native `PackedShape::evaluate`: original terms outside original
ascending lanes, and each product starts at its raw coefficient. A lane is
added before the next lane is evaluated. Invalid unchecked getters are
explicit failures; shape/factor guards run before the first product. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldPackedExpression
open NativeGoldPackedShape (Shape Term)
open NativeGoldPackedZeroWire (Row)
open NativeFieldRepresentation (GoldWord goldValue)
open NativeGoldArithmetic (add mul)
open NativeUsizeMessage (Usize)
open NativeFields (Goldilocks)

def read (factors : List Row) (index : Usize) (lane : ℕ) : Option GoldWord :=
  (factors[index.val]?).bind (fun row => row.val[lane]?)

def product (factors : List Row) (lane : ℕ) : List Usize → GoldWord → Option GoldWord
  | [],current => some current
  | index::rest,current => (read factors index lane).bind (fun value => product factors lane rest (mul current value))

def applyTerm (factors : List Row) (term : Term) : ℕ → List GoldWord → Option (List GoldWord)
  | _,[] => some []
  | lane,current::tail => (product factors lane term.2.val term.1).bind (fun value =>
      let next := add current value
      (applyTerm factors term (lane+1) tail).map (fun rest => next::rest))

def terms (factors : List Row) : List Term → List GoldWord → Option (List GoldWord)
  | [],current => some current
  | term::rest,current => (applyTerm factors term 0 current).bind (terms factors rest)

def dimensions (shape : Shape) (factors : List Row) : Bool :=
  decide (factors.length = shape.numFactors.val) && factors.all (fun row => decide (row.val.length = shape.width.val))

def evaluate (shape : Shape) (factors : List Row) : Option (List GoldWord) :=
  (NativeGoldPackedShape.validate shape).bind (fun _ =>
    if dimensions shape factors then terms factors shape.terms.val (List.replicate shape.width.val 0) else none)

theorem dimensions_iff (shape : Shape) (factors : List Row) : dimensions shape factors = true ↔
    factors.length = shape.numFactors.val ∧ ∀ row ∈ factors, row.val.length = shape.width.val := by
  simp only [dimensions,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]

theorem applyTerm_length (factors : List Row) (term : Term) (lane : ℕ) (input output : List GoldWord)
    (computed : applyTerm factors term lane input = some output) : output.length = input.length := by
  induction input generalizing lane output with
  | nil => have same := Option.some.inj computed; subst output; rfl
  | cons current tail ih =>
      obtain ⟨value,_,mapped⟩ := Option.bind_eq_some_iff.mp computed
      obtain ⟨rest,read,same⟩ := Option.map_eq_some_iff.mp mapped
      cases same
      exact congrArg Nat.succ (ih (lane+1) rest read)

theorem terms_length (factors : List Row) (items : List Term) (input output : List GoldWord)
    (computed : terms factors items input = some output) : output.length = input.length := by
  induction items generalizing input with
  | nil => have same := Option.some.inj computed; subst output; rfl
  | cons term rest ih =>
      obtain ⟨next,applied,later⟩ := Option.bind_eq_some_iff.mp computed
      exact (ih next later).trans (applyTerm_length factors term 0 input next applied)

theorem evaluate_spec (shape : Shape) (factors : List Row) (output : List GoldWord)
    (computed : evaluate shape factors = some output) :
    NativeGoldPackedShape.Admitted shape ∧ factors.length = shape.numFactors.val ∧
      (∀ row ∈ factors, row.val.length = shape.width.val) ∧ output.length = shape.width.val ∧
      terms factors shape.terms.val (List.replicate shape.width.val 0) = some output := by
  obtain ⟨degree,validated,rest⟩ := Option.bind_eq_some_iff.mp computed
  have admitted := ((NativeGoldPackedShape.validate_iff shape degree).mp validated).1
  split at rest
  · rename_i checked
    have dimensions := (dimensions_iff shape factors).mp checked
    exact ⟨admitted,dimensions.1,dimensions.2,by
      simpa only [List.length_replicate] using terms_length factors shape.terms.val _ output rest,rest⟩
  · contradiction

theorem product_value (factors : List Row) (lane : ℕ) (indices : List Usize) (value : Usize → Goldilocks)
    (getters : ∀ index ∈ indices, (read factors index lane).map goldValue = some (value index)) (current : GoldWord) :
    (product factors lane indices current).map goldValue = some (goldValue current*(indices.map value).prod) := by
  induction indices generalizing current with
  | nil => simp only [product,Option.map_some,List.map_nil,List.prod_nil,mul_one]
  | cons index rest ih =>
      obtain ⟨raw,found,meaning⟩ := Option.map_eq_some_iff.mp (getters index List.mem_cons_self)
      have later := ih (fun entry member => getters entry (List.mem_cons_of_mem index member)) (mul current raw)
      simpa only [product,found,Option.bind_some,NativeGoldArithmetic.mul_value,meaning,List.map_cons,List.prod_cons,mul_assoc] using later

theorem applyTerm_value (factors : List Row) (term : Term) (lane : ℕ) (input output : List GoldWord)
    (computed : applyTerm factors term lane input = some output) :
    List.Forall₂ (fun prior result => ∃ productValue, product factors prior.2 term.2.val term.1 = some productValue ∧
      goldValue result = goldValue prior.1+goldValue productValue) (input.zipIdx lane) output := by
  induction input generalizing lane output with
  | nil => have same := Option.some.inj computed; subst output; exact .nil
  | cons current tail ih =>
      obtain ⟨value,found,mapped⟩ := Option.bind_eq_some_iff.mp computed
      obtain ⟨rest,read,same⟩ := Option.map_eq_some_iff.mp mapped
      cases same
      have later := ih (lane+1) rest read
      rw [List.zipIdx_cons]
      exact .cons ⟨value,found,NativeGoldArithmetic.add_value current value⟩ later

end FormalProof4FHE.HasteBoots.NativeGoldPackedExpression
