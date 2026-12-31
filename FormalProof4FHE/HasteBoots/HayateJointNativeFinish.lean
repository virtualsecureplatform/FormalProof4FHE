module
public import FormalProof4FHE.HasteBoots.HayateJointNativeLink

@[expose] public section
/-! Execute result serialization, the linked child
fingerprint and the final Result mapping. An owner mismatch
prevents a successful return. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open HayateDesign NativeFields
open HayateGoldSix (K)
open NativeRootMessage (Digest)
open Wire Wire.Replay
open HayateDeferredBytes (Layout Evaluations Transforms)
open HayatePayload (Stream)
open HayateStagePrefix (Size)
open HayateDeferredStages (stages)
open HayateDeferredParser (dimension)
open HayateDeferredLayout (Source)
open HayateProfiles (Tape)
open WhirProofBytes (Vec)
set_option maxRecDepth 36000
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 1024

namespace NativeBatch

variable {r t d n i : ℕ} {w : Fin 1024} {lift : Bool} {p : HayateReadRows.Plan r}
    {pf : Vectors.Proof}

open HayateSwitch.Source
open InputIndexedOracle (World)
open NativeTranscript (Transcript utf8 appendBytes challengeBytes requestInput finishLinkedChild)
namespace Link

variable (W : World) (parent child : Transcript) (result : Digest)


def finishCall : Calls Token Event := fun id args m =>
  match id,args with
  | 207,[.ptr k,l,.custom (.digest d)] => do
    let .custom (.child owner s) := m.slots k | none
    let t := appendBytes s (Source.collect byte l) (List.ofFn d)
    return (.empty,m.write k (.custom (.child owner t)))
  | 208,[.ptr j,.ptr k] => do
    let .custom (.parent p) := m.slots j | none
    let .custom (.child owner t) := m.slots k | none
    if p = owner ∧ p.profile = t.profile then
      let key := requestInput t (utf8 "classical child finish") 64
      let out := (finishLinkedChild W p t (utf8 label)).run.1
      let mem := (m.write j (.custom (.parent out.1))).write k .empty
      some (.absent,{mem with state := .linked key out.1 out.2})
    else some (.present .empty,m)
  | 209,[v,_] => some (v,m)
  | _,_ => none

def finishVM : Machine Token Event := ⟨fun _ => .empty,finishCall W⟩

def startFinish (owner : Transcript) : Progress Token Event :=
  .atBlock 0 ⟨fun
    | 1 => .ptr 30
    | 2 => .ptr 31
    | 3 => .custom (.digest result)
    | 30 => .custom (.parent parent)
    | 31 => .custom (.child owner child)
    | _ => .empty, .none⟩

def runFinish (owner : Transcript) :=
  (finishVM W).run Library.finish (startFinish parent child result owner) 4

def endStep (m : Locals Token Event) : Option (Slot × Locals Token Event) :=
  let out := linked W parent child result
  let mem := (m.write 30 (.custom (.parent out.1))).write 31 .empty
  some (Cell.absent,{mem with state := .linked (finishInput child result) out.1 out.2})

def finalLocals (owner : Transcript) : Locals Token Event :=
  match (finishVM W).run Library.finish (startFinish parent child result owner) 1 with
  | .atBlock _ m => {m with slots := Bank.update (finishVM W).globals m.slots (Library.finish.blocks[1]'(by decide)).body}
  | _ => ⟨fun _ => .empty,.none⟩

theorem finish_call (owner : Transcript) :
    let m := finalLocals W parent child result owner
    finishCall W 208 [.ptr 30,.ptr 31] m =
      if parent = owner ∧ parent.profile = child.profile then endStep W parent child result m
      else some (.present .empty,m) := by
  rfl

theorem join_step (owner : Transcript) (ans : Slot) (m : Locals Token Event)
    (h : finishCall W 208 [.ptr 30,.ptr 31] (finalLocals W parent child result owner) =
      some (ans,m)) :
    (finishVM W).run Library.finish (startFinish parent child result owner) 2 =
      .atBlock 4 (m.write 11 ans) := by
  change (finishVM W).finish (finalLocals W parent child result owner)
    (Library.finish.blocks[1]'(by decide)).exit = _
  exact Library.Code.direct_ok (finishVM W) (args := [.ptr 30,.ptr 31]) (id := 208) rfl h

theorem finish_eq (owner : Transcript) :
    runFinish W parent child result owner =
      if parent = owner ∧ parent.profile = child.profile then
        .returned .absent (.linked (finishInput child result)
          (linked W parent child result).1 (linked W parent child result).2)
      else .returned (.present .empty) .none := by
  have h := finish_call W parent child result owner
  dsimp only [endStep] at h
  rw [runFinish,show (4 : ℕ) = 2+2 from rfl,Machine.run_add]
  split
  · next yes =>
    rw [ite_eq_left yes] at h
    rw [join_step W parent child result owner _ _ h]
    rfl
  · next no =>
    rw [ite_eq_right no] at h
    rw [join_step W parent child result owner _ _ h]
    rfl

end Link

end NativeBatch

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
