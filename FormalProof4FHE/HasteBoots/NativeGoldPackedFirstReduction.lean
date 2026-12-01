module
public import FormalProof4FHE.HasteBoots.NativeGoldPackedChallengeMeaning
public import FormalProof4FHE.HasteBoots.NativeGoldPackedChecks
@[expose] public section

/-! Literal native first-claim reduction. Every output lane evaluates all
original first polynomials at that lane's one challenge and accumulates the
row-major mixing products in original column order. No field-normalized
replacement messages, independent matrix or evaluation certificate is input. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldPackedFirstReduction
open NativeFieldRepresentation (GoldWord goldValue)
open NativeFields (Goldilocks goldilocksModulus)
open NativeGoldPackedZeroWire (Row First Proof)
open NativeGoldPackedShape (Shape)
open NativeGoldArithmetic (add mul)
open scoped BigOperators

def sumFrom {A : Type} (term : A → Option GoldWord) : List A → GoldWord → Option GoldWord
  | [],out => some out
  | column::rest,out => (term column).bind (fun value => sumFrom term rest (add out value))

def term (width : ℕ) (first : First) (mixing : List GoldWord) (point : GoldWord) (row column : ℕ) : Option GoldWord :=
  (mixing[row*width+column]?).bind (fun coefficient => (first.val[column]?).bind (fun message =>
    (NativeGoldBaseInterpolation.interpolate message.val point).map (mul coefficient)))

def lane (width : ℕ) (first : First) (mixing points : List GoldWord) (row : Fin width) : Option GoldWord :=
  (points[row.val]?).bind (fun point => sumFrom (fun column : Fin width => term width first mixing point row.val column.val)
    (List.ofFn (fun column : Fin width => column)) 0)

def initial (width : ℕ) (first : First) (mixing points : List GoldWord) : Option (List GoldWord) :=
  (List.ofFn (fun row : Fin width => row)).mapM (lane width first mixing points)

def initialBatch (width : ℕ) (proof : Proof) (mixing points : List GoldWord) : Option (List (List GoldWord)) :=
  proof.val.mapM (fun certificate => initial width certificate.first mixing points)

noncomputable section

private theorem mapM_related {A B : Type} (items : List A) (f : A → Option B) (output : List B)
    (computed : items.mapM f = some output) : List.Forall₂ (fun item value => f item = some value) items output := by
  induction items generalizing output with
  | nil => have same := Option.some.inj computed; subst output; exact .nil
  | cons item rest ih =>
      cases head : f item with
      | none => simp [List.mapM_cons,head] at computed
      | some value =>
          cases tail : rest.mapM f with
          | none => simp [List.mapM_cons,head,tail] at computed
          | some values =>
              have same : value::values = output := by simpa [List.mapM_cons,head,tail] using computed
              subst output
              exact .cons head (ih values tail)

theorem initialBatch_related (width : ℕ) (proof : Proof) (mixing points : List GoldWord) (output : List (List GoldWord))
    (computed : initialBatch width proof mixing points = some output) :
    List.Forall₂ (fun certificate values => initial width certificate.first mixing points = some values) proof.val output :=
  mapM_related proof.val _ output computed

theorem initialBatch_length (width : ℕ) (proof : Proof) (mixing points : List GoldWord) (output : List (List GoldWord))
    (computed : initialBatch width proof mixing points = some output) : output.length = proof.val.length :=
  (initialBatch_related width proof mixing points output computed).length_eq.symm

theorem sumFrom_value {A : Type} (items : List A) (term : A → Option GoldWord) (meaning : A → Goldilocks)
    (correct : ∀ item ∈ items, (term item).map goldValue = some (meaning item)) (out : GoldWord) :
    (sumFrom term items out).map goldValue = some (goldValue out+(items.map meaning).sum) := by
  induction items generalizing out with
  | nil => simp only [sumFrom,Option.map_some,List.map_nil,List.sum_nil,add_zero]
  | cons item rest ih =>
      obtain ⟨value,computed,same⟩ := Option.map_eq_some_iff.mp (correct item List.mem_cons_self)
      have later := ih (fun entry member => correct entry (List.mem_cons_of_mem item member)) (add out value)
      simpa only [sumFrom,computed,Option.bind_some,NativeGoldArithmetic.add_value,same,List.map_cons,
        List.sum_cons,add_assoc] using later

def polynomials (width degree : ℕ) (first : First) (count : first.val.length = width)
    (widths : ∀ message ∈ first.val, message.val.length = degree+1) : Fin width → Polynomial Goldilocks :=
  fun column => NativeGoldBaseInterpolation.polynomial degree
    (first.val[column.val]'(by rw [count]; exact column.isLt)).val
    (widths _ (List.getElem_mem (by rw [count]; exact column.isLt)))

def mixingValue (width : ℕ) (mixing : List GoldWord) (size : mixing.length = width*width) :
    Fin width → Fin width → Goldilocks :=
  fun row column => goldValue (mixing[row.val*width+column.val]'(by
    rw [size]; exact NativeGoldMatrixMeaning.address_bound width row column))

def pointValue (width : ℕ) (points : List GoldWord) (size : points.length = width) : Fin width → Goldilocks :=
  fun row => goldValue (points[row.val]'(by rw [size]; exact row.isLt))

theorem initial_value (width degree : ℕ) (first : First) (count : first.val.length = width)
    (widths : ∀ message ∈ first.val, message.val.length = degree+1) (small : degree < goldilocksModulus)
    (mixing points : List GoldWord) (mixSize : mixing.length = width*width) (pointSize : points.length = width) :
    (initial width first mixing points).map (List.map goldValue) = some (List.ofFn
      (PackedZeroFirst.reduce (polynomials width degree first count widths)
        (mixingValue width mixing mixSize) (pointValue width points pointSize))) := by
  have atLane (row : Fin width) : (lane width first mixing points row).map goldValue = some
      (PackedZeroFirst.reduce (polynomials width degree first count widths)
        (mixingValue width mixing mixSize) (pointValue width points pointSize) row) := by
    have pointInside : row.val < points.length := by rw [pointSize]; exact row.isLt
    let point := points[row.val]'pointInside
    have atColumn (column : Fin width) :
        (term width first mixing point row.val column.val).map goldValue = some
          (mixingValue width mixing mixSize row column *
            (polynomials width degree first count widths column).eval (goldValue point)) := by
      have firstInside : column.val < first.val.length := by rw [count]; exact column.isLt
      have mixInside : row.val*width+column.val < mixing.length := by
        rw [mixSize]; exact NativeGoldMatrixMeaning.address_bound width row column
      obtain ⟨value,computed,correct⟩ := NativeGoldBaseInterpolation.interpolate_complete degree
        (first.val[column.val]'firstInside).val (widths _ (List.getElem_mem firstInside)) small point
      simp only [term,List.getElem?_eq_getElem mixInside,List.getElem?_eq_getElem firstInside,
        Option.bind_some,computed,Option.map_some,NativeGoldArithmetic.mul_value,correct,mixingValue,polynomials]
    have summed := sumFrom_value (List.ofFn (fun column : Fin width => column))
      (fun column : Fin width => term width first mixing point row.val column.val)
      (fun column => mixingValue width mixing mixSize row column *
        (polynomials width degree first count widths column).eval (goldValue point)) (fun column _ => atColumn column) 0
    simpa only [lane,List.getElem?_eq_getElem pointInside,Option.bind_some,List.map_ofFn,Fin.sum_ofFn,
      Function.comp_def,show goldValue 0 = 0 from rfl,zero_add,PackedZeroFirst.reduce,pointValue,point] using summed
  have actual := NativeGoldLagrangeWeights.mapM_project (List.ofFn (fun row : Fin width => row))
    (lane width first mixing points) goldValue
    (PackedZeroFirst.reduce (polynomials width degree first count widths)
      (mixingValue width mixing mixSize) (pointValue width points pointSize)) (fun row _ => atLane row)
  simpa only [initial,List.map_ofFn,Function.comp_def] using actual

/-- Native first-message success derives the complete first-reduction
semantics, including its degree and all original message accesses. -/
theorem checked_initial_value (shape : Shape) (first : First)
    (checked : NativeGoldPackedChecks.checkFirst shape first = true) (mixing points : List GoldWord)
    (mixSize : mixing.length = shape.width.val*shape.width.val) (pointSize : points.length = shape.width.val) :
    ∃ degree, NativeGoldPackedShape.validate shape = some degree ∧
      ∃ count : first.val.length = shape.width.val,
      ∃ widths : ∀ message ∈ first.val, message.val.length = degree+1,
      (initial shape.width.val first mixing points).map (List.map goldValue) = some (List.ofFn
        (PackedZeroFirst.reduce (polynomials shape.width.val degree first count widths)
          (mixingValue shape.width.val mixing mixSize) (pointValue shape.width.val points pointSize))) := by
  obtain ⟨degree,accepted,count,rows⟩ := NativeGoldPackedChecks.first_checked shape first checked
  let widths : ∀ message ∈ first.val, message.val.length = degree+1 := fun message member => (rows message member).1
  refine ⟨degree,accepted,count,widths,?_⟩
  exact initial_value shape.width.val degree first count widths
    (by have small := (NativeGoldPackedShape.validated_degree shape degree accepted).2.1; omega)
    mixing points mixSize pointSize

end
end FormalProof4FHE.HasteBoots.NativeGoldPackedFirstReduction
