module
public import FormalProof4FHE.HasteBoots.HayateJointFlowSnapshots
public import FormalProof4FHE.HasteBoots.HayateJointFlowTrace

@[expose] public section
/-! An extracted token produces either no effective address or one
address, with its exact parent and child bytes at the call site. -/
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

open HayateFlow (receipt)
open HayateFieldRequest (address)

theorem entry (call : HayateRustTokens.Event W x token y xs)
    (h : Seen enc log x here) :
    HayateCallList.effective xs = [] ∨
      ∃ key, HayateCallList.effective xs = [key] ∧ Snapshot enc log x.parent key here := by
  cases call with
  | hash _ other => exact .inl (by simp [HayateCallList.effective,other])
  | snapshot => exact .inl (by simp [HayateCallList.effective,HayateRustTokens.snapshot,HayateDomains.checkpoint h.frame])
  | parent _ _ linked =>
    exact .inl (by simp [HayateCallList.effective,HayateRustTokens.snapshot,HayateDomains.checkpoint (h.parent linked)])
  | append => exact .inl rfl
  | fork a b fit len =>
    exact .inl (by simp [HayateCallList.effective,HayateDomains.seed h.frame fit len])
  | finish => exact .inl (by simp [HayateCallList.effective,HayateDomains.finish h.frame])
  | bytes a n fit _ ordinary =>
    have valid : TranscriptFrame.Valid ⟨2,a,littleEndian 8 n⟩ :=
      ⟨fit,by rw [TranscriptFrame.littleEndian_length];decide⟩
    have yes : effective ⟨2,a,littleEndian 8 n⟩ = true := by
      simp [effective,ordinary.1,ordinary.2]
    have key := (HayateDomains.bytes h.frame fit n).mpr ordinary
    exact .inr ⟨requestInput x.current a n,by simp [HayateCallList.effective,key],h.at_draw valid yes⟩
  | field a n z fit =>
    have no : ¬challenge (receipt z) := HayateDomains.receipt z.phase.consumed
    have key : challenge (address x.current a n) ↔ a ≠ identity :=
      HayateDomains.field h.frame fit HayateCollector.prime n
    by_cases typed : a = identity
    · have ignored : ¬challenge (address x.current a n) := fun k => key.mp k typed
      exact .inl (by simp [HayateCallList.effective,ignored,no])
    exact .inr ⟨address x.current a n,by simp [HayateCallList.effective,key.mpr typed,no],
      h.at_draw (HayateRustFrames.field_valid fit n)
        (by simp [effective,show a ≠ utf8 "typed extension identity" from typed])⟩

end CircuitFlow

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
