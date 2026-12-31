module
public import FormalProof4FHE.HasteBoots.HayateJointFlowTrace

@[expose] public section
/-! Preserve the parent structure across a projected call
and count the public claim slots consumed by the circuit timeline. -/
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

open NativeBatch (parentLabel)
open HayateRustFrames (values misses)
variable {r : ℕ} {plan : HayateReadRows.Plan r}
    {u : NativeBatch.Input plan} {pf : Vectors.Proof}

theorem Regular.sealed (h : Regular enc log n s es) (space : n < 4)
    (p : NativeBatch.Path W u pf s) (ok : NativeBatch.Fits u pf) (result : Digest)
    (seed : Journal.held enc log (NativeBatch.Path.forkKey u s).input
      (block W (NativeBatch.Path.forkKey u s).input 0 64))
    (finish : Journal.held enc log (p.finishKey result) (block W (p.finishKey result) 0 64)) :
    Regular enc log (n+1) (p.closed result).1 (p.completed es result) := by
  have step : Regular enc log n (NativeBatch.parentStep u s) es :=
    h.quiet ⟨by change (utf8 parentLabel).length < _;decide +kernel,ok.claims⟩
      (by simp [effective]) (by decide)
  have fit : (utf8 NativeBatch.label).length < lengthLimit := by decide +kernel
  have val : (utf8 NativeBatch.contextLabel).length < lengthLimit := by decide +kernel
  have active := (step.fork space fit val seed).1
  exact active.parked.link space fit finish

theorem preserves (run : Trace W x ts y xs) (start : x.parent = none)
    (init : Regular enc log x.children x.current es) (endp : y.parent = none)
    (avoid : ∀ token ∈ ts, misses parentLabel token) :
    values parentLabel y.current = values parentLabel x.current := by
  have top : HayateRustFrames.held x := by
    rw [HayateRustFrames.held,HayateRustFrames.outer,start]
    exact ⟨init.hist.dec,by simp⟩
  have eq := HayateRustFrames.unchanged run top avoid
  simpa only [HayateRustFrames.outer,endp,start] using eq

theorem clean_start (app : Bytes) (profile : Digest) (fit : app.length < lengthLimit) :
    values parentLabel (NativeTranscript.new app profile) = [] := by
  have tag : TranscriptFrame.decodeAll (NativeTranscript.new app profile).input =
      some (HayateParent.header app profile) := by
    apply (TranscriptFrame.decodeAll_eq_some_iff ..).mpr
    constructor
    · intro t ht
      simp only [HayateParent.header,List.mem_cons,List.not_mem_nil,or_false] at ht
      rcases ht with rfl|rfl|rfl
      · unfold TranscriptFrame.Valid;decide +kernel
      · exact ⟨by change (utf8 "application").length < _;decide +kernel,fit⟩
      exact ⟨by change (utf8 "trusted profile").length < _;decide +kernel,
        by rw [List.length_ofFn];decide⟩
    simp only [NativeTranscript.new,absorb,HayateParent.header,TranscriptFrame.encodeMany,
      List.nil_append,List.append_assoc,List.append_nil]
  rw [values,frames,tag]
  rfl

open ByteOracle (Outer outer)
open Circuit.Replay.Screen (index)
variable {off L : ℕ}

def Ready (L : ℕ) (enc : X ↪ Bytes) (log : Log X) (x : Cursor) (off slot : ℕ) :=
  x.parent = none ∧ (values parentLabel x.current).length = slot ∧
    ∃ es, Regular enc log x.children x.current es ∧ (drawLog L es).length = off

theorem ready_start (app : Bytes) (profile : Digest) (fit : app.length < lengthLimit)
    (main : app ≠ HayateChildren.app) :
    Ready L enc log (HayateFlow.start app profile) 0 0 :=
  ⟨rfl,by rw [HayateFlow.start];exact congrArg List.length (clean_start app profile fit),
    [],Regular.start app profile fit main,rfl⟩

end CircuitFlow

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
