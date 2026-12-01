module
public import FormalProof4FHE.HasteBoots.NativePrefixCodec
public import FormalProof4FHE.HasteBoots.NativeFieldRepresentation
public import FormalProof4FHE.HasteBoots.NativePackedInterpolation
@[expose] public section

/-! The actual packed sum-of-products metadata determines its interpolation
degree. Raw coefficients and ordered/repeated factor indices retain their
serde spelling. Validation includes both checked usize multiplications and
the native strict characteristic guard. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldPackedShape
open NativePrefixCodec (Vector Codec usize vector product transport)
open NativeUsizeMessage (Usize)
open NativeFieldRepresentation (GoldWord)
open NativeFields (goldilocksModulus)
open InputIndexedOracle (Input)

abbrev Term := GoldWord × Vector Usize

structure Shape where
  numVariables : Usize
  width : Usize
  numFactors : Usize
  terms : Vector Term
  deriving DecidableEq

def shapeEquiv : (Usize × Usize × Usize × Vector Term) ≃ Shape where
  toFun := fun value => ⟨value.1,value.2.1,value.2.2.1,value.2.2.2⟩
  invFun := fun shape => ⟨shape.numVariables,shape.width,shape.numFactors,shape.terms⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

def termCodec : Codec Term := product usize (vector usize)
def shapeCodec : Codec Shape :=
  transport (product usize (product usize (product usize (vector termCodec)))) shapeEquiv

theorem shape_encode (shape : Shape) : shapeCodec.encode shape =
    usize.encode shape.numVariables ++ (usize.encode shape.width ++
      (usize.encode shape.numFactors ++ (vector termCodec).encode shape.terms)) := rfl

theorem shape_prefix (shape : Shape) (suffix : Input) :
    shapeCodec.read (shapeCodec.encode shape ++ suffix) = some (shape,suffix) :=
  shapeCodec.read_encode shape suffix

theorem shape_injective : Function.Injective shapeCodec.encode := shapeCodec.encode_injective

def maxArity (shape : Shape) : ℕ := shape.terms.val.foldr (fun term rest => max term.2.val.length rest) 0

def roundDegree (shape : Shape) : ℕ := (2*shape.width.val-1)*maxArity shape

/-- The accepted domain of native `PackedShape::validate`. The result is
derived from the full original term list, rather than supplied as metadata. -/
def Admitted (shape : Shape) : Prop :=
  shape.width.val ≠ 0 ∧ shape.numFactors.val ≠ 0 ∧ shape.terms.val ≠ [] ∧ shape.numVariables.val < 64 ∧
    (∀ term ∈ shape.terms.val, term.2.val ≠ [] ∧ ∀ index ∈ term.2.val, index.val < shape.numFactors.val) ∧
    2*shape.width.val < 2^64 ∧ roundDegree shape < 2^64 ∧ roundDegree shape+1 < goldilocksModulus

def admissible (shape : Shape) : Bool :=
  decide (shape.width.val ≠ 0) && decide (shape.numFactors.val ≠ 0) &&
    !shape.terms.val.isEmpty && decide (shape.numVariables.val < 64) &&
    shape.terms.val.all (fun term => !term.2.val.isEmpty && term.2.val.all (fun index =>
      decide (index.val < shape.numFactors.val))) &&
    decide (2*shape.width.val < 2^64) && decide (roundDegree shape < 2^64) &&
    decide (roundDegree shape+1 < goldilocksModulus)

theorem admissible_iff (shape : Shape) : admissible shape = true ↔ Admitted shape := by
  simp [admissible,Admitted,List.all_eq_true,and_assoc]

def validate (shape : Shape) : Option ℕ :=
  if admissible shape then some (roundDegree shape) else none

theorem validate_iff (shape : Shape) (degree : ℕ) :
    validate shape = some degree ↔ Admitted shape ∧ degree = roundDegree shape := by
  by_cases admitted : admissible shape = true <;> simp [validate,admitted,←admissible_iff,eq_comm]

private theorem length_le_fold (terms : List Term) (term : Term) (member : term ∈ terms) :
    term.2.val.length ≤ terms.foldr (fun item rest => max item.2.val.length rest) 0 := by
  induction terms with
  | nil => simp only [List.not_mem_nil] at member
  | cons head tail ih =>
      rcases List.mem_cons.mp member with same | later
      · subst term; exact Nat.le_max_left _ _
      · exact (ih later).trans (Nat.le_max_right _ _)

theorem arity_le (shape : Shape) (term : Term) (member : term ∈ shape.terms.val) :
    term.2.val.length ≤ maxArity shape := length_le_fold shape.terms.val term member

theorem arity_positive (shape : Shape) (admitted : Admitted shape) : 0 < maxArity shape := by
  obtain ⟨term,member⟩ := List.exists_mem_of_ne_nil shape.terms.val admitted.2.2.1
  have positive := List.length_pos_iff.mpr (admitted.2.2.2.2.1 term member).1
  exact positive.trans_le (arity_le shape term member)

/-- Enough consecutive entries for every native adjacent-lane access follows
from the actual shape's nonempty products and positive width. -/
theorem interpolation_capacity (shape : Shape) (degree : ℕ) (accepted : validate shape = some degree) :
    2*shape.width.val ≤ degree+1 := by
  obtain ⟨admitted,rfl⟩ := (validate_iff shape degree).mp accepted
  exact NativePackedInterpolation.interpolation_capacity (Nat.pos_of_ne_zero admitted.1)
    (arity_positive shape admitted)

theorem validated_degree (shape : Shape) (degree : ℕ) (accepted : validate shape = some degree) :
    0 < degree ∧ degree+1 < goldilocksModulus ∧ degree < 2^64 := by
  obtain ⟨admitted,rfl⟩ := (validate_iff shape degree).mp accepted
  refine ⟨Nat.mul_pos (by have positive := Nat.pos_of_ne_zero admitted.1; omega)
    (arity_positive shape admitted),admitted.2.2.2.2.2.2.2,admitted.2.2.2.2.2.2.1⟩

end FormalProof4FHE.HasteBoots.NativeGoldPackedShape
