module
public import FormalProof4FHE.HasteBoots.HayateJointFlowBranch

@[expose] public section
/-! Prove both Rust fork transitions from recorded requests.
Seal the completed child's local draws as one event in the parent. -/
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

theorem Regular.fork (h : Regular enc log n s es) (space : n < 4)
    (fit : a.length < lengthLimit) (len : b.length < lengthLimit)
    (hit : Journal.held enc log (seedInput s a b) (block W (seedInput s a b) 0 64)) :
    let z := (forkChild W s a b).run.1
    Active enc log n z.1 a z.2 es ∧ localKeys z.2.input = [] := by
  let d := block W (seedInput s a b) 0 64
  have marked := h.quiet (k := 6) (a := a) (b := b) ⟨fit,len⟩
    (by simp [effective]) (by decide)
  have ask : Regular enc log n (HayateChild.seed s a b) es :=
    marked.quiet ⟨by decide +kernel,by rw [TranscriptFrame.littleEndian_length];decide⟩
      (by simp [effective,HayateSeeds.label]) (by decide)
  have parked := ask.quiet (k := 3) (a := utf8 "classical child seed") (b := List.ofFn d)
    ⟨by change (utf8 "classical child seed").length < _;decide +kernel,
      by rw [List.length_ofFn];decide⟩ (by simp [effective]) (by decide)
  refine ⟨⟨parked,fit,space,_,d,s.profile,b,ask.hist,hit,?_,
    NativeChildSeedView.forkChild_header _ _ _ _ fit len⟩,?_⟩
  · have valid : TranscriptFrame.Valid ⟨3,utf8 "classical child seed",List.ofFn d⟩ :=
      ⟨by change (utf8 "classical child seed").length < _;decide +kernel,
       by rw [List.length_ofFn];decide⟩
    change (HayateChild.seed s a b).input =
      unpark (absorb (HayateChild.seed s a b) 3 (utf8 "classical child seed") (List.ofFn d))
    rw [unpark,(HayateParent.next ask.hist.dec valid).2,List.dropLast_concat,ask.hist.dec.exact]
  have eq : (forkChild W s a b).run.1.2.input =
      TranscriptFrame.encodeMany (NativeChildSeedView.seededFrames s.profile a b d) :=
    NativeChildSeedView.forkChild_input W s a b
  rw [localKeys,frames,eq,TranscriptFrame.decodeAll_encodeMany _
    (NativeChildSeedView.seededFrames_valid s.profile a b d fit len)]
  rfl

theorem Regular.link {addr : Bytes} (h : Regular enc log n owner es) (space : n < 4)
    (fit : a.length < lengthLimit) (hit : Journal.held enc log addr (block W addr 0 64)) :
    Regular enc log (n+1) (absorb owner 7 a (List.ofFn (block W addr 0 64)))
      (es ++ [.inr addr]) := by
  have valid : TranscriptFrame.Valid ⟨7,a,List.ofFn (block W addr 0 64)⟩ :=
    ⟨fit,by rw [List.length_ofFn];decide⟩
  have e := HayateParent.next h.hist.dec valid
  apply h.extended valid space
  refine ⟨e.1,?_,?_⟩
  · rw [e.2,HayateHistory.closed]
    exact append_link h.hist.links hit
  rw [e.2,HayateHistory.closed,HayateHistory.add,h.hist.count]
  rfl

theorem Watching.fork (h : Watching enc log n park s here)
    (empty : park = none) (space : n < 4)
    (fit : a.length < lengthLimit) (len : b.length < lengthLimit)
    (hit : Journal.held enc log (seedInput s a b) (block W (seedInput s a b) 0 64)) :
    let z := (forkChild W s a b).run.1
    Watching enc log n (some (z.1,a)) z.2 here := by
  subst park
  cases h with
  | root h =>
    obtain ⟨next,keys⟩ := h.fork space fit len hit
    have res := Watching.child next
    rwa [keys,List.append_nil] at res

theorem Watching.finish (h : Watching enc log n park s here)
    (openBranch : park = some (owner,a))
    (hit : Journal.held enc log (finishInput s) (block W (finishInput s) 0 64)) :
    Watching enc log (n+1) none (finishLinkedChild W owner s a).run.1.1 here := by
  subst park
  cases h with
  | child h =>
    have last : localKeys (finishInput s) = localKeys s.input :=
      h.quiet ⟨by decide +kernel,by rw [TranscriptFrame.littleEndian_length];decide⟩
        (by simp [effective]) (by decide)
    have now := Watching.root (h.parked.link h.space h.small hit)
    simp only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      emit,last] at now
    exact now

end CircuitFlow

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
