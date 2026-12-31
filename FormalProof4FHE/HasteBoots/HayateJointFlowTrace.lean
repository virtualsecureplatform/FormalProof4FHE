module
public import FormalProof4FHE.HasteBoots.HayateJointFlowRequests

@[expose] public section
/-! Read back every challenge prefix from an executed
Rust token trace. The list of names is the effective subsequence
of the actual SHAKE inputs. -/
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

theorem step (call : HayateRustTokens.Event W x token y xs)
    (h : Seen enc log x here) (record : Logged enc log W xs) :
    Reached enc log y here xs := by
  cases call with
  | hash _ other => exact only h other
  | snapshot => exact only h (HayateDomains.checkpoint h.frame)
  | parent _ _ linked => exact only h (HayateDomains.checkpoint (h.parent linked))
  | append a v fit len =>
    exact stayed (h.quiet (k := 1) (a := a) (b := v) ⟨fit,len⟩
      (by simp [effective]) (by decide)) rfl
  | bytes _ _ fit len ordinary => exact bytes h fit W len ordinary
  | field _ _ _ fit _ _ read => exact field h fit read
  | fork a b fit len empty space =>
    have no := HayateDomains.seed h.frame fit len
    have kept : retained (seedInput x.current a b) := by
      refine ⟨?_,no⟩
      simp only [seedInput,requestInput,absorb,List.head?_append,h.frame.1]
      rfl
    exact only (h.fork empty space fit len (record _ List.mem_cons_self kept)) no
  | finish u a active =>
    have no := HayateDomains.finish h.frame
    have kept : retained (finishInput x.current) := by
      refine ⟨?_,no⟩
      simp only [finishInput,requestInput,absorb,List.head?_append,h.frame.1]
      rfl
    exact only (h.finish active (record _ List.mem_cons_self kept)) no

theorem trace (run : Trace W x ts y xs) (h : Seen enc log x here)
    (record : Logged enc log W xs) : Reached enc log y here xs := by
  induction run generalizing here with
  | nil => exact stayed h rfl
  | cons call _ ih =>
    have now := step call h (fun k hk => record k (List.mem_append_left _ hk))
    exact now.append (ih now.1 (fun k hk => record k (List.mem_append_right _ hk)))

theorem finished (h : Reached enc log y here xs) (top : y.parent = none) :
    ∃ es, Regular enc log y.children y.current es ∧
      es.flatMap emit = here ++ HayateCallList.effective xs := by
  have state := h.1
  unfold Seen at state
  rw [top] at state
  generalize here ++ HayateCallList.effective xs = all at state ⊢
  cases state with
  | root r => exact ⟨_,r,rfl⟩

theorem advanced (run : Trace W x ts y xs)
    (record : Logged enc log W xs) (start : x.parent = none)
    (init : Regular enc log x.children x.current es) (endp : y.parent = none) :
    Pages enc log (es.flatMap emit) (HayateCallList.effective xs) ∧
    ∃ next, Regular enc log y.children y.current next ∧
      next.flatMap emit = es.flatMap emit ++ HayateCallList.effective xs := by
  have h : Seen enc log x (es.flatMap emit) := by
    unfold Seen
    rw [start]
    exact .root init
  have result := trace run h record
  exact ⟨result.2,finished result endp⟩

end CircuitFlow

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
