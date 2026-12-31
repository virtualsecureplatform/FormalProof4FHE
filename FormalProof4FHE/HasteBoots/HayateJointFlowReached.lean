module
public import FormalProof4FHE.HasteBoots.HayateJointFlowVisit
public import FormalProof4FHE.HasteBoots.HayateJointFlowPrefix

@[expose] public section
/-! Identify the exact page at every scheduled challenge of an
accepted circuit trace, including offsets across intervening openings. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open NativeFields
open NativeRootMessage (Digest)
open Wire (Bytes)
open NativeBatch (History append_link drawLog)
open HayateConsistency (Log)
open InputIndexedOracle (World block)
open HayateHistory (Event Page frames scan cost emit localKeys isChild)
open HayateParent (decoded)
open HayateChildren (effective)
open NativeChildSeedView (HasHeader)
open NativeTranscript (Transcript utf8 absorb appendBytes challengeBytes requestInput
  finishField forkChild finishLinkedChild)
open TranscriptFrame (Frame lengthLimit littleEndian)
open HayateAncestry (seedInput finishInput)
open HayateRustTokens (Token Trace)
open HayateFlow (Cursor identity)
open HayateDomains (challenge framed)
open NativeFieldVector (State)
set_option maxRecDepth 22000
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 1024

namespace CircuitFlow
variable {X : Type} {enc : X ↪ Bytes} {log : Log X}
    {n j : ℕ} {es : List Event} {s t owner : Transcript} {W : World}
    {here xs ys : List Bytes} {k : Fin 9} {a b : Bytes} {x y z : Cursor}
    {ts : List Token} {token : Token} {park : Option (Transcript × Bytes)}

open ByteOracle (Outer outer)
open Circuit.Replay.Screen (index)
variable {L off slot : ℕ} {names : List (Outer L)} {key : Outer L}

theorem reached (run : Trace W x ts y xs) (first : Ready L enc log x off slot)
    (record : Logged enc log W xs)
    (order : HayateCallList.effective xs = names.map (outer L))
    (get : names[j]? = some key) :
    ∃ p events, Visit W x ts j (outer L key) p ∧
      Journal.Written enc log (outer L key) (snapshot p (outer L key) events) ∧
      ((snapshot p (outer L key) events).keys.filterMap (index (outer L))).drop off =
        names.take (j+1) := by
  obtain ⟨start,_,es,init,count⟩ := first
  have seen : Seen enc log x (es.flatMap emit) := by
    unfold Seen
    rw [start]
    exact .root init
  have located : (HayateCallList.effective xs)[j]? = some (outer L key) := by
    rw [order,List.getElem?_map,get]
    rfl
  obtain ⟨p,visits,events,written,prior⟩ := visit run seen record located
  have eq : (snapshot p (outer L key) events).keys =
      es.flatMap emit ++ (HayateCallList.effective xs).take (j+1) := by
    rw [List.take_add_one,located,prior,List.append_assoc]
    rfl
  refine ⟨p,events,visits,written,?_⟩
  rw [eq,order,List.filterMap_append,←List.map_take,NativeBatch.select_map,←count]
  exact List.drop_append_length

end CircuitFlow

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
