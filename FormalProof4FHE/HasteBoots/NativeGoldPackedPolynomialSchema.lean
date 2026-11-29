module
public import FormalProof4FHE.HasteBoots.NativeGoldPackedExpressionMeaning
public import FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPreflight
@[expose] public section

/-! The original validated native metadata determines finite product arities,
consecutive-node capacity, and honest first/tail polynomial degree bounds.
The actual reduced term array supplies the appended EQ factor bound. No
caller supplies an independent degree or factor-index certificate. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldPackedPolynomialSchema
open NativeGoldPackedShape (Shape Admitted maxArity roundDegree)
open NativeGoldPackedExpressionMeaning (TermIndex nativeTerm arity coefficient factorIndex)
open NativeFieldRepresentation (GoldWord)
open NativeUsizeMessage (Usize)
open NativeFields (Goldilocks goldilocksModulus)

theorem arity_bound (shape : Shape) (term : TermIndex shape) : arity shape term ≤ maxArity shape :=
  NativeGoldPackedShape.arity_le shape (nativeTerm shape term) (List.get_mem _ _)

theorem node_capacity (shape : Shape) (admitted : Admitted shape) : 2*shape.width.val ≤ goldilocksModulus := by
  have validated := (NativeGoldPackedShape.validate_iff shape (roundDegree shape)).mpr ⟨admitted,rfl⟩
  have capacity := NativeGoldPackedShape.interpolation_capacity shape (roundDegree shape) validated
  have small := (NativeGoldPackedShape.validated_degree shape (roundDegree shape) validated).2.1
  exact capacity.trans (Nat.le_of_lt small)

noncomputable def nodes (shape : Shape) (admitted : Admitted shape) : PackedSumcheckRound.Node shape.width.val ↪ Goldilocks :=
  NativePackedInterpolation.nodes goldilocksModulus (node_capacity shape admitted)

theorem reduced_layout (shape reduced : Shape) (computed : NativeGoldPackedZeroPreflight.reducedShape shape = some reduced) :
    ∃ count : reduced.terms.val.length = shape.terms.val.length, ∀ term : TermIndex shape,
      let selected : TermIndex reduced := ⟨term.val,by rw [count]; exact term.isLt⟩
      (nativeTerm reduced selected).1 = (nativeTerm shape term).1 ∧
        (nativeTerm reduced selected).2.val = (nativeTerm shape term).2.val ++ [shape.numFactors] := by
  have original := (NativeGoldPackedZeroPreflight.reduced_spec shape reduced computed).2.2.2
  have count := congrArg List.length original
  simp only [List.length_map] at count
  refine ⟨count,?_⟩
  intro term
  have inside : term.val < reduced.terms.val.length := by rw [count]; exact term.isLt
  have atIndex := congrArg (fun items : List (GoldWord × List Usize) => items[term.val]?) original
  simp only [List.getElem?_map,List.getElem?_eq_getElem inside,List.getElem?_eq_getElem term.isLt,
    Option.map_some,Option.some.injEq] at atIndex
  have same := Prod.mk.inj atIndex
  simpa only [nativeTerm,List.get_eq_getElem] using same

theorem reduced_arity_bound (shape reduced : Shape)
    (computed : NativeGoldPackedZeroPreflight.reducedShape shape = some reduced) (term : TermIndex shape) :
    arity shape term+1 ≤ maxArity reduced := by
  obtain ⟨count,layout⟩ := reduced_layout shape reduced computed
  let selected : TermIndex reduced := ⟨term.val,by rw [count]; exact term.isLt⟩
  have size := congrArg List.length (layout term).2
  simp only [List.length_append,List.length_singleton] at size
  have bounded := arity_bound reduced selected
  change (nativeTerm reduced selected).2.val.length ≤ maxArity reduced at bounded
  rw [size] at bounded
  exact bounded

theorem first_degree {Suffix : Type} [Fintype Suffix] (shape : Shape) (admitted : Admitted shape)
    (tables : Fin shape.numFactors.val → Bool → Suffix → Fin shape.width.val → Goldilocks)
    (equality : Fin shape.width.val → Suffix → Goldilocks) (point : Fin shape.width.val) :
    (PackedZeroFirst.polynomial (nodes shape admitted) (arity shape) (coefficient shape) (factorIndex shape admitted)
      tables equality point).natDegree ≤ roundDegree shape := by
  exact PackedZeroFirst.polynomial_degree _ _ _ _ tables equality (maxArity shape) (arity_bound shape) point

theorem tail_degree {Suffix : Type} [Fintype Suffix] (shape reduced : Shape) (admitted : Admitted shape)
    (computed : NativeGoldPackedZeroPreflight.reducedShape shape = some reduced)
    (tables : (Fin shape.numFactors.val ⊕ Unit) → Bool → Suffix → Fin shape.width.val → Goldilocks) :
    (PackedSumcheckRound.polynomial (nodes shape admitted) (fun term => arity shape term+1) (coefficient shape)
      (PackedZeroFirst.reducedIndices (arity shape) (factorIndex shape admitted)) tables).natDegree ≤ roundDegree reduced := by
  have bound := PackedSumcheckRound.polynomial_degree (nodes shape admitted) (fun term => arity shape term+1) (coefficient shape)
    (PackedZeroFirst.reducedIndices (arity shape) (factorIndex shape admitted)) tables (maxArity reduced) (reduced_arity_bound shape reduced computed)
  have width := (NativeGoldPackedZeroPreflight.reduced_spec shape reduced computed).2.1
  simpa only [roundDegree,width] using bound

theorem metadata_schema (shape : Shape) (info : NativeGoldPackedZeroPreflight.Info)
    (computed : NativeGoldPackedZeroPreflight.metadata shape = some info) :
    Admitted shape ∧ Admitted info.reduced ∧ info.degree = roundDegree shape ∧
      info.tailDegree = roundDegree info.reduced ∧ 2*shape.width.val ≤ goldilocksModulus ∧
      ∀ term : TermIndex shape, arity shape term+1 ≤ maxArity info.reduced := by
  have metadata := NativeGoldPackedZeroPreflight.metadata_spec shape info computed
  have original := (NativeGoldPackedShape.validate_iff shape info.degree).mp metadata.1
  have reduced := (NativeGoldPackedShape.validate_iff info.reduced info.tailDegree).mp metadata.2.2.2
  exact ⟨original.1,reduced.1,original.2,reduced.2,node_capacity shape original.1,reduced_arity_bound shape info.reduced metadata.2.2.1⟩

end FormalProof4FHE.HasteBoots.NativeGoldPackedPolynomialSchema
