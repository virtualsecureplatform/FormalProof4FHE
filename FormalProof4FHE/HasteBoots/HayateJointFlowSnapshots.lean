module
public import FormalProof4FHE.HasteBoots.HayateJointFlowBranch

@[expose] public section
/-! Recover the actual frame bytes at a draw. For a child, remove
only the seed response from the parked parent to obtain its request. -/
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

def snapshot (park : Option (Transcript × Bytes)) (key : Bytes) (events : List Event) : Page :=
  match park with
  | none => ⟨key,events,none⟩
  | some (p,_) => ⟨unpark p,events,some key⟩

def Snapshot (enc : X ↪ Bytes) (log : Log X) (park : Option (Transcript × Bytes))
    (key : Bytes) (before : List Bytes) :=
  ∃ events, Journal.Written enc log key (snapshot park key events) ∧
    (snapshot park key events).keys = before ++ [key]

theorem Watching.at_draw (h : Watching enc log n park s here)
    (valid : TranscriptFrame.Valid ⟨k,a,b⟩) (yes : effective ⟨k,a,b⟩ = true) :
    Snapshot enc log park (absorb s k a b).input here := by
  cases h with
  | root h =>
    obtain ⟨_,page⟩ := h.draw valid yes
    exact ⟨_,page,by simp [snapshot,Page.keys,emit]⟩
  | child h =>
    have next := h.more valid
    obtain ⟨p,d,pr,ctx,hist,hit,prior,header⟩ := next.quoted
    rename_i owner label events
    refine ⟨events,?_,?_⟩
    · simp only [snapshot,←prior]
      exact ⟨hist.links,hist.count.trans_le next.space.le,
        .inr ⟨(HayateChild.header header).2,rfl,d,header.quote,hit⟩⟩
    simp [snapshot,Page.keys,h.draw valid yes,List.append_assoc]

end CircuitFlow

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
