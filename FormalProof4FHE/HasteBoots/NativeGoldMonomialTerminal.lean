module
public import FormalProof4FHE.HasteBoots.NativeGoldMonomialEvaluation
@[expose] public section

/-! The public-factor terminal guard of canonical monomial verification.
It evaluates the original plan at the actual ZeroCheck query and checks the
two original proof vectors with that public factor. No terminal-value frame
is emitted on this native path. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldMonomialTerminal
open NativeGoldMonomialWire (Proof productShape)
open NativeGoldPbsPublicInputs (Plan)
open NativeGoldBlockCode (Tables Stored)
open NativeBrakedownContext (Parameters)
open NativeGoldPackedZeroVerifier (Subclaim)
open NativeLookupRequestWire (Row)
open NativeGoldPcsWire (Query)

structure Prepared where
  publicValue : Row
  first : Row
  last : Row
  query : Query
def factors (work : Prepared) : List Row := [work.first,work.publicValue,work.last]
def prepare (tables : Tables) (plan : Plan) (pp : Parameters Stored) (proof : Proof) (claim : Subclaim) : Option Prepared :=
  (NativeGoldMonomialEvaluation.evaluate tables plan pp.width claim.query).bind (fun words =>
    (NativeGoldNttRelationData.vector words).bind (fun publicValue =>
      (proof.values.val[0]?).bind (fun first => (proof.values.val[1]?).bind (fun last =>
        if NativeGoldPackedTerminal.check (productShape pp) claim [first,publicValue,last] then
          (NativeGoldPcsWire.fromPairs claim.query).map (fun query => ⟨publicValue,first,last,query⟩)
        else none))))
theorem prepare_spec (tables : Tables) (plan : Plan) (pp : Parameters Stored) (proof : Proof) (claim : Subclaim) (work : Prepared)
    (computed : prepare tables plan pp proof claim = some work) :
    NativeGoldMonomialEvaluation.evaluate tables plan pp.width claim.query = some work.publicValue.val ∧
      proof.values.val[0]? = some work.first ∧ proof.values.val[1]? = some work.last ∧
      NativeGoldPackedTerminal.check (productShape pp) claim (factors work) = true ∧ work.query.models = claim.query := by
  obtain ⟨words,publicAt,rest⟩ := Option.bind_eq_some_iff.mp computed
  obtain ⟨publicValue,packedAt,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨first,firstAt,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨last,lastAt,rest⟩ := Option.bind_eq_some_iff.mp rest
  split at rest
  · rename_i checked
    obtain ⟨query,queryAt,same⟩ := Option.map_eq_some_iff.mp rest
    cases same
    exact ⟨by rw [NativeGoldNttRelationData.vector_spec _ _ packedAt]; exact publicAt,
      firstAt,lastAt,checked,NativeGoldPcsWire.fromPairs_spec _ _ queryAt⟩
  · cases rest
/-- The successful terminal check starts openings on the packed
ZeroCheck query and the original proof rows. -/
theorem prepare_of_checked (tables : Tables) (plan : Plan) (pp : Parameters Stored)
    (proof : Proof) (claim : Subclaim) (work : Prepared)
    (evaluated : NativeGoldMonomialEvaluation.evaluate tables plan pp.width claim.query =
      some work.publicValue.val)
    (first : proof.values.val[0]? = some work.first)
    (last : proof.values.val[1]? = some work.last)
    (checked : NativeGoldPackedTerminal.check (productShape pp) claim (factors work) = true)
    (query : NativeGoldPcsWire.fromPairs claim.query = some work.query) :
    prepare tables plan pp proof claim = some work := by
  have packed : NativeGoldNttRelationData.vector work.publicValue.val = some work.publicValue := by
    rw [NativeGoldNttRelationData.vector, dite_eq_left work.publicValue.property]
  simp only [factors] at checked
  simp only [prepare, evaluated, Option.bind_some, packed, first, last, checked,
    ite_true, query, Option.map_some]

theorem lane_checked (tables : Tables) (plan : Plan) (pp : Parameters Stored) (proof : Proof) (claim : Subclaim) (work : Prepared)
    (computed : prepare tables plan pp proof claim = some work) :
    ∃ actual, NativeGoldPackedExpression.evaluate (productShape pp) (factors work) = some actual ∧
      ∃ (actualSize : actual.length = pp.width.val) (equalitySize : claim.equality.length = pp.width.val)
        (expectedSize : claim.expected.length = pp.width.val),
        ∀ lane : Fin pp.width.val,
          NativeFieldRepresentation.goldValue (actual[lane.val]'(by rw [actualSize]; exact lane.isLt)) *
            NativeFieldRepresentation.goldValue (claim.equality[lane.val]'(by rw [equalitySize]; exact lane.isLt)) =
          NativeFieldRepresentation.goldValue (claim.expected[lane.val]'(by rw [expectedSize]; exact lane.isLt)) :=
  NativeGoldPackedTerminal.lane_checked _ _ _ (prepare_spec tables plan pp proof claim work computed).2.2.2.1

end FormalProof4FHE.HasteBoots.NativeGoldMonomialTerminal
