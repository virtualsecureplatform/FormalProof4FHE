module
public import FormalProof4FHE.HasteBoots.NativeGoldSingleZeroReturned
public import FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPublicFactor
@[expose] public section

/-! Public EQ field meaning of the actual initialized single verifier.
Points and mixing functions read the actual stored raw vectors. The fold
uses only the native tail and its actual validated matrix payloads. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldSinglePublicEquality
open NativeGoldPackedShape (Shape)
open NativeGoldPackedZeroWire (Instance)
open NativeGoldPackedZeroVerifier (Subclaim)
open NativeGoldCoefficientsQuery (Pair)
open NativeGoldPackedZeroDimensions (Geometry)
open NativeGoldSingleZeroVerifier (statement certificate)
open NativeFieldRepresentation (goldValue)
open NativeGoldPackedMeaning (pairValue)
open NativeGoldPackedZeroPublicFactor (pointWords mixingWords)
open NativeTranscript (Transcript)
open InputIndexedOracle (World)

theorem contract_factor (shape : Shape) (proof : Instance) (geometry : Geometry (statement shape) (certificate proof))
    (machine : NativeGoldPackedZeroVerifier.Machine) (first : Pair) (claim : Subclaim)
    (contract : NativeGoldPackedZeroReturned.Contract geometry machine first [claim])
    (valid : ∀ pair ∈ first::machine.state.tail,
      NativeGoldMatrix.validate pair.zero shape.width.val = true ∧ NativeGoldMatrix.validate pair.one shape.width.val = true) :
    ∃ points, machine.state.equalities = [points] ∧
      ∃ (pointCount : points.length = shape.width.val) (pointWidths : ∀ point ∈ points, point.length = machine.state.tail.length)
        (mixingSize : machine.state.mixing.length = shape.width.val*shape.width.val),
        claim.equality.map goldValue = List.ofFn
          (FlatMatrixFold.foldAll (machine.state.tail.map (pairValue shape.width.val))
            (PackedPublicEquality.nativeMixedTable
              (fun index => NativeGoldPackedPublicEqualityMeaning.pointValues shape.width.val machine.state.tail
                (pointWords shape.width.val machine.state.tail.length points pointCount pointWidths index))
              (fun lane index => goldValue (mixingWords shape.width.val machine.state.mixing mixingSize lane index)))) := by
  have firstAt : geometry.first = shape := Option.some.inj geometry.head.symm
  have equalityCount : machine.state.equalities.length = 1 := contract.progress.equalities.count.trans contract.progress.done
  obtain ⟨points,pointsAt⟩ := List.length_eq_one_iff.mp equalityCount
  have expectedCount : machine.state.expected.length = 1 := contract.progress.expectedCount
  obtain ⟨expected,expectedAt⟩ := List.length_eq_one_iff.mp expectedCount
  have related := contract.ordered
  rw [pointsAt,expectedAt] at related
  have computed : NativeGoldPackedPublicEquality.evaluate shape.width.val points machine.state.mixing machine.state.tail = some claim.equality := by
    cases related with
    | cons head tail => exact head.2.2
  have pointDimensions := contract.progress.equalities.widths points (by
    change points ∈ machine.state.equalities
    rw [pointsAt]
    exact List.mem_cons_self)
  have pointCount : points.length = shape.width.val := by simpa only [firstAt] using pointDimensions.1
  have mixingSize : machine.state.mixing.length = shape.width.val*shape.width.val := by simpa only [firstAt] using contract.progress.mixing
  have tailLength : machine.state.tail.length = geometry.first.numVariables.val-1 := by
    have pairs : machine.state.tail = machine.rounds.map NativeGoldPackedZeroVerifier.CompletedRound.pair := contract.progress.tail
    have rounds : machine.state.round = machine.rounds.length := contract.progress.round
    rw [pairs,List.length_map,←rounds,contract.complete]
  have pointWidths : ∀ point ∈ points, point.length = machine.state.tail.length := by
    intro point member
    exact (pointDimensions.2 point member).trans tailLength.symm
  refine ⟨points,pointsAt,pointCount,pointWidths,mixingSize,?_⟩
  have meaning := NativeGoldPackedPublicEqualityMeaning.native_fold_value shape.width.val machine.state.tail
    (fun pair member => valid pair (List.mem_cons_of_mem first member))
    (pointWords shape.width.val machine.state.tail.length points pointCount pointWidths)
    (mixingWords shape.width.val machine.state.mixing mixingSize)
  rw [NativeGoldPackedZeroPublicFactor.pointWords_rebuild,NativeGoldPackedZeroPublicFactor.mixingWords_rebuild,computed] at meaning
  exact Option.some.inj meaning

theorem initialized (parent : Transcript) (shape : Shape) (proof : Instance) (fuel : ℕ) (world : World) (claim : Subclaim)
    (finished : (NativeGoldSingleZeroVerifier.execute shape proof fuel (NativeGoldSingleZeroVerifier.initial parent shape proof) world).1.inner.control = .finished [claim]) :
    let machine := (NativeGoldSingleZeroVerifier.execute shape proof fuel (NativeGoldSingleZeroVerifier.initial parent shape proof) world).1.inner
    ∃ points, machine.state.equalities = [points] ∧
      ∃ (pointCount : points.length = shape.width.val) (pointWidths : ∀ point ∈ points, point.length = machine.state.tail.length)
        (mixingSize : machine.state.mixing.length = shape.width.val*shape.width.val),
        claim.equality.map goldValue = List.ofFn
          (FlatMatrixFold.foldAll (machine.state.tail.map (pairValue shape.width.val))
            (PackedPublicEquality.nativeMixedTable
              (fun index => NativeGoldPackedPublicEqualityMeaning.pointValues shape.width.val machine.state.tail
                (pointWords shape.width.val machine.state.tail.length points pointCount pointWidths index))
              (fun lane index => goldValue (mixingWords shape.width.val machine.state.mixing mixingSize lane index)))) := by
  obtain ⟨geometry,first,contract,valid⟩ := NativeGoldSingleZeroReturned.query_valid parent shape proof fuel world [claim] finished
  exact contract_factor shape proof geometry _ first claim contract valid

end FormalProof4FHE.HasteBoots.NativeGoldSinglePublicEquality
