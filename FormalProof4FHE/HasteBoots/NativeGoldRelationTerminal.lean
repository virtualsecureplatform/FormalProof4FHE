module
public import FormalProof4FHE.HasteBoots.NativeGoldPackedTerminal
public import FormalProof4FHE.HasteBoots.NativeGoldRelationPreflight
public import FormalProof4FHE.HasteBoots.NativeGoldPcsWire
@[expose] public section

/-! Terminal part of the actual single canonical relation verifier. Raw
factor vectors are checked against the single returned subclaim and bound
before sequential single-source PCS verification. There is no registry
push, deduplication, shared packet or deferred seal on this native path. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldRelationTerminal
open NativeGoldPackedShape (Shape)
open NativeGoldPackedZeroWire (First)
open NativeGoldPackedZeroVerifier (Subclaim)
open NativeTranscript (Transcript)

def bindValues (parent : Transcript) (values : First) : Transcript :=
  NativeTranscript.appendBytes parent (NativeTranscript.utf8 "packed relation terminal values")
    (NativeGoldPackedZeroWire.firstCodec.encode values)

def terminal (parent : Transcript) (shape : Shape) (claim : Subclaim) (values : First) : Option Transcript :=
  if NativeGoldPackedTerminal.check shape claim values.val then some (bindValues parent values) else none

theorem terminal_spec (parent bound : Transcript) (shape : Shape) (claim : Subclaim) (values : First)
    (executed : terminal parent shape claim values = some bound) :
    NativeGoldPackedTerminal.check shape claim values.val = true ∧ bound = bindValues parent values := by
  unfold terminal at executed
  split at executed
  · rename_i checked
    exact ⟨checked,(Option.some.inj executed).symm⟩
  · contradiction

theorem bindValues_input (parent : Transcript) (values : First) :
    (bindValues parent values).input = parent.input ++ TranscriptFrame.encode
      ⟨1,NativeTranscript.utf8 "packed relation terminal values",NativeGoldPackedZeroWire.firstCodec.encode values⟩ := rfl

theorem query_available (parent : Transcript) (shape : Shape) (proof : NativeGoldPackedZeroWire.Instance) (fuel : ℕ)
    (world : InputIndexedOracle.World) (claim : Subclaim)
    (finished : (NativeGoldSingleZeroVerifier.execute shape proof fuel (NativeGoldSingleZeroVerifier.initial parent shape proof) world).1.inner.control = .finished [claim]) :
    ∃ query, NativeGoldPcsWire.fromPairs claim.query = some query ∧ query.models = claim.query := by
  obtain ⟨geometry,first,contract,valid⟩ := NativeGoldSingleZeroReturned.query_valid parent shape proof fuel world [claim] finished
  have dimensions := contract.dimensions claim List.mem_cons_self
  have shapeAt : geometry.first = shape := Option.some.inj geometry.head.symm
  have count : claim.query.length < 2^64 := by
    rw [dimensions.2.1,shapeAt]
    exact shape.numVariables.isLt
  have fits : ∀ pair ∈ claim.query, NativeGoldPcsWire.pairFits pair := by
    intro pair member
    rw [dimensions.1] at member
    have matrices := valid pair member
    exact ⟨NativeGoldPcsWire.valid_fits _ _ matrices.1,NativeGoldPcsWire.valid_fits _ _ matrices.2⟩
  obtain ⟨query,converted⟩ := NativeGoldPcsWire.fromPairs_complete claim.query count fits
  exact ⟨query,converted,NativeGoldPcsWire.fromPairs_spec claim.query query converted⟩

end FormalProof4FHE.HasteBoots.NativeGoldRelationTerminal
