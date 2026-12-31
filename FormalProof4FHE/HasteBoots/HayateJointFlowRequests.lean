module
public import FormalProof4FHE.HasteBoots.HayateJointFlowPages

@[expose] public section
/-! Byte and field challenges expose a new page before
their response. The typed identity and receipt contribute no page. -/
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

open HayateFlow (drawn receipt)
open HayateFieldRequest (address phase)

variable (h : Seen enc log x here) (fit : a.length < lengthLimit)
include h fit

theorem bytes (W : World) (len : n < lengthLimit)
    (ordinary : a ≠ HayateSeeds.label ∧ a ≠ utf8 "classical child finish") :
    Reached enc log (drawn x (challengeBytes W x.current a n).run.1.2 1)
      here [requestInput x.current a n] := by
  have ask : TranscriptFrame.Valid ⟨2,a,littleEndian 8 n⟩ :=
    ⟨fit,by rw [TranscriptFrame.littleEndian_length];decide⟩
  have yes : effective ⟨2,a,littleEndian 8 n⟩ = true := by
    simp [effective,ordinary.1,ordinary.2]
  have ordinaryKey := (HayateDomains.bytes h.frame fit n).mpr ordinary
  have reply : TranscriptFrame.Valid ⟨3,a,(challengeBytes W x.current a n).run.1.1⟩ :=
    ⟨fit,by rw [NativeTranscript.challenge_length];exact len⟩
  obtain ⟨advance,page⟩ := h.draw ask yes
  rw [Reached,show HayateCallList.effective [requestInput x.current a n] =
    [requestInput x.current a n] from by simp [HayateCallList.effective,ordinaryKey]]
  exact ⟨advance.quiet reply (by simp [effective]) (by decide),Pages.one page⟩

theorem field {r : State} (read : HayateStreamField.read W x.current a n = some r) :
    Reached enc log (drawn x (finishField W r.phase).run.1 (if a = identity then 0 else 1))
      here [address x.current a n,receipt r] := by
  have ask := HayateRustFrames.field_valid fit n
  have answer : TranscriptFrame.Valid
      ⟨5,a,(NativeTranscript.receipt W r.phase.consumed).run.1⟩ :=
    ⟨fit,by rw [NativeTranscript.receipt_length];decide⟩
  have noReceipt : ¬challenge (receipt r) := HayateDomains.receipt r.phase.consumed
  have key : challenge (address x.current a n) ↔ a ≠ identity :=
    HayateDomains.field h.frame fit HayateCollector.prime n
  rw [HayateRustFrames.received x.current read]
  by_cases typed : a = identity
  · have ignore := h.quiet ask (by simp [effective,typed,identity]) (by decide)
    apply stayed (ignore.quiet answer (by simp [effective]) (by decide))
    have no : ¬challenge (address x.current a n) := fun k => (key.mp k) typed
    simp [HayateCallList.effective,no,noReceipt]
  obtain ⟨next,page⟩ := h.draw ask (by simp [effective,show a ≠ utf8 "typed extension identity" from typed])
  have eq : HayateCallList.effective [address x.current a n,receipt r] =
      [address x.current a n] := by simp [HayateCallList.effective,key.mpr typed,noReceipt]
  rw [Reached,eq]
  exact ⟨next.quiet answer (by simp [effective]) (by decide),Pages.one page⟩

end CircuitFlow

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
