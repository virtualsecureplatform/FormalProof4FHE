module
public import FormalProof4FHE.HasteBoots.StoredLinearMessageCost
public import FormalProof4FHE.HasteBoots.ParentSeedRequestCost
import all Init.Data.String.Defs
@[expose] public section

/-! Original linear-frame sources with complete measured message decoding.
No relation suffix is ignored when recognizing a context/root mention. -/
namespace FormalProof4FHE.HasteBoots.StoredLinearFramesCost
open InputIndexedOracle (Input)
open TranscriptFrame (Frame)
open StoredLinearMessageCost (Stored view)
open SolverOperationCost (Run)

def label : Input := NativeGoldLinearMessage.label

def linearView (frame : Frame) : Option NativeGoldLinearMessage.Data :=
  if frame.kind = 1 ∧ frame.label = label then NativeExactCodec.read NativeGoldLinearMessage.codec frame.message else none

def frameLinear (frame : Frame) : Run (Option Stored) :=
  if frame.kind = 1 then
    let named := BytePrefixMatchCost.equal label frame.label
    if named.value then
      let batch := StoredLinearMessageCost.decode frame.message
      ⟨batch.value,named.cost+batch.cost+5⟩
    else ⟨none,named.cost+3⟩
  else ⟨none,2⟩

theorem frameLinear_value (frame : Frame) : (frameLinear frame).value.map view = linearView frame := by
  by_cases kind : frame.kind = 1 <;> by_cases named : frame.label = label <;>
    simp only [frameLinear,linearView,BytePrefixMatchCost.equal_value,
      Eq.comm (a := label) (b := frame.label),kind,named,and_true,and_false,ite_true,ite_false,
      decide_true,decide_false,Bool.false_eq_true,StoredLinearMessageCost.decode_value,Option.map_none]

theorem linear_sources_value (frame : Frame) (named : frame.label = label) :
    (frameLinear frame).value.map (fun data => (StoredSourceVectorReadCost.view data.sources).val) =
      NativeRootInputView.frameSources frame := by
  have notRegistry : label ≠ NativeCanonicalLookupWire.registryLabel := by
    unfold label NativeGoldLinearMessage.label NativeCanonicalLookupWire.registryLabel NativeTranscript.utf8
    decide +kernel
  have notBinding : label ≠ NativeCanonicalLookupWire.label := by
    unfold label NativeGoldLinearMessage.label NativeCanonicalLookupWire.label NativeTranscript.utf8
    decide +kernel
  have notBatch : label ≠ NativeTranscript.utf8 "mw batched row-code v1" := by
    unfold label NativeGoldLinearMessage.label NativeTranscript.utf8
    decide +kernel
  dsimp only [label] at notRegistry notBinding notBatch
  have reference := congrArg (Option.map (fun data : NativeGoldLinearMessage.Data => data.1.val))
    (frameLinear_value frame)
  by_cases kind : frame.kind = 1 <;>
    simpa only [linearView,kind,named,and_true,and_self,ite_true,ite_false,Option.map_map,
      Function.comp_def,view,NativeRootInputView.frameSources,notRegistry,notBinding,notBatch,
      label,Option.map_none] using reference

theorem frameLinear_cost (frame : Frame) :
    (frameLinear frame).cost ≤ 1400*frame.message.length+6*label.length+2014 := by
  have named := BytePrefixMatchCost.equal_cost label frame.label
  have size := Nat.min_le_left label.length frame.label.length
  have decoded := StoredLinearMessageCost.decode_cost frame.message
  simp only [frameLinear]
  split
  · split <;> dsimp only <;> omega
  · dsimp only; omega
end FormalProof4FHE.HasteBoots.StoredLinearFramesCost
