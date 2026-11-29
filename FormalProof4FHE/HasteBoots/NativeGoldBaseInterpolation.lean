module
public import FormalProof4FHE.HasteBoots.NativeGoldInverse
public import FormalProof4FHE.HasteBoots.NativeInterpolationPolynomial
@[expose] public section

/-! The native packed verifier interpolates raw base-field messages. Instantiate
the literal scan/factorial/reverse-accumulator algorithm with lazy Goldilocks
arithmetic; equality normalizes for comparison and serialization retains raw
words. Failed unchecked division is explicit. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldBaseInterpolation
open NativeFields (Goldilocks goldilocksModulus)
open NativeFieldRepresentation (GoldWord goldValue goldCanonical)
open NativeInterpolationCore (Arithmetic Hom)

def equal (left right : GoldWord) : Bool := decide (goldCanonical left = goldCanonical right)

def divide (left right : GoldWord) : Option GoldWord :=
  (NativeGoldInverse.tryInverse right).map (NativeGoldArithmetic.mul left)

def arithmetic : Arithmetic GoldWord :=
  ⟨0,1,NativeGoldArithmetic.add,NativeGoldArithmetic.sub,NativeGoldArithmetic.mul,
    NativeGoldArithmetic.neg,equal,divide⟩

def interpolate (values : List GoldWord) (point : GoldWord) : Option GoldWord :=
  NativeInterpolationCore.interpolate arithmetic values point

noncomputable section

theorem equal_value (left right : GoldWord) :
    equal left right = (NativeInterpolationField.arithmetic Goldilocks).equal
      (goldValue left) (goldValue right) := by
  apply Bool.eq_iff_iff.mpr
  simp only [equal,NativeInterpolationField.arithmetic,decide_eq_true_eq]
  exact (NativeFieldRepresentation.goldValue_eq_iff left right).symm

theorem divide_value (left right : GoldWord) :
    (divide left right).map goldValue =
      (NativeInterpolationField.arithmetic Goldilocks).divide (goldValue left) (goldValue right) := by
  have inverse := NativeGoldInverse.tryInverse_value right
  calc
    _ = ((NativeGoldInverse.tryInverse right).map goldValue).map (fun value => goldValue left * value) := by
      simp only [divide,Option.map_map,Function.comp_def,NativeGoldArithmetic.mul_value]
    _ = _ := by
      rw [inverse]
      by_cases zero : goldValue right = 0 <;>
        simp only [zero,ite_true,ite_false,Option.map_none,Option.map_some,
          NativeInterpolationField.arithmetic,div_eq_mul_inv]

theorem arithmetic_hom : Hom arithmetic (NativeInterpolationField.arithmetic Goldilocks) goldValue where
  map_zero := rfl
  map_one := rfl
  map_add := NativeGoldArithmetic.add_value
  map_sub := NativeGoldArithmetic.sub_value
  map_mul := NativeGoldArithmetic.mul_value
  map_neg := NativeGoldArithmetic.neg_value
  map_equal := equal_value
  map_divide := divide_value

theorem interpolate_value (values : List GoldWord) (point : GoldWord) :
    (interpolate values point).map goldValue =
      NativeInterpolationCore.interpolate (NativeInterpolationField.arithmetic Goldilocks)
        (values.map goldValue) (goldValue point) :=
  NativeInterpolationCore.interpolate_map arithmetic_hom values point

def polynomial (degree : ℕ) (values : List GoldWord) (width : values.length = degree+1) : Polynomial Goldilocks :=
  NativeInterpolationPolynomial.polynomial degree (values.map goldValue)
    (by simpa only [List.length_map] using width)

theorem nodes_nonzero (degree : ℕ) (small : degree < goldilocksModulus) :
    ∀ j, 0 < j → j ≤ degree → (j : Goldilocks) ≠ 0 := by
  intro j positive inside zero
  exact Nat.not_dvd_of_pos_of_lt positive (inside.trans_lt small)
    ((CharP.cast_eq_zero_iff Goldilocks goldilocksModulus j).mp zero)

theorem polynomial_degree (degree : ℕ) (values : List GoldWord) (width : values.length = degree+1)
    (small : degree < goldilocksModulus) : (polynomial degree values width).natDegree ≤ degree :=
  NativeInterpolationPolynomial.polynomial_degree degree (values.map goldValue) _ (nodes_nonzero degree small)

theorem polynomial_node (degree : ℕ) (values : List GoldWord) (width : values.length = degree+1)
    (small : degree < goldilocksModulus) (node : Fin (degree+1)) :
    (polynomial degree values width).eval (node.val : Goldilocks) =
      goldValue (values[node.val]'(by rw [width]; exact node.isLt)) := by
  have atNode := NativeInterpolationPolynomial.polynomial_node degree (values.map goldValue)
    (by simpa only [List.length_map] using width) (nodes_nonzero degree small) node
  simpa only [polynomial,List.getElem_map] using atNode

/-- Every received width-valid vector supplies its own polynomial. The
literal raw interpolation succeeds at all points, including node hits. -/
theorem interpolate_polynomial (degree : ℕ) (values : List GoldWord) (width : values.length = degree+1)
    (small : degree < goldilocksModulus) (point : GoldWord) :
    (interpolate values point).map goldValue =
      some ((polynomial degree values width).eval (goldValue point)) := by
  rw [interpolate_value]
  exact NativeInterpolationPolynomial.interpolate_value degree (values.map goldValue) _ (nodes_nonzero degree small) _

theorem interpolate_complete (degree : ℕ) (values : List GoldWord) (width : values.length = degree+1)
    (small : degree < goldilocksModulus) (point : GoldWord) :
    ∃ result, interpolate values point = some result ∧
      goldValue result = (polynomial degree values width).eval (goldValue point) :=
  Option.map_eq_some_iff.mp (interpolate_polynomial degree values width small point)

theorem interpolate_zero_node (first : GoldWord) (rest : List GoldWord) (point : GoldWord)
    (zero : goldValue point = 0) : interpolate (first::rest) point = some first := by
  apply NativeInterpolationCore.interpolate_at_zero arithmetic first rest point
  change equal point 0 = true
  rw [equal_value]
  simp [NativeInterpolationField.arithmetic,zero,show goldValue 0 = 0 from rfl]

end
end FormalProof4FHE.HasteBoots.NativeGoldBaseInterpolation
