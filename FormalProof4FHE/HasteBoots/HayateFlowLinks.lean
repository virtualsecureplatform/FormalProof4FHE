module
public import FormalProof4FHE.HasteBoots.HayateFlowState
import all Init.Data.String.Defs

@[expose] public section
/-!
# The reader invariant at fork and finish

The parked transcript retains the seed response. The active
child must rejoin exactly that parent. Both hash lookups use
the log of the same execution, including calls after the join.
-/
namespace FormalProof4FHE.HasteBoots.HayateFlowLinks

open InputIndexedOracle (Input World block)
open NativeTranscript (Transcript utf8 forkChild finishLinkedChild challengeBytes)
open TranscriptFrame (lengthLimit littleEndian)
open HayateOperations (Branch)
open HayateAncestry (seedInput finishInput)
open HayateFlow (Cursor split join parked)
open HayateFlowState (Valid Tagged tagged)
open WhirMultiProof (Cache)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1450000
set_option maxRecDepth 22000

variable {db : Cache} {xs : List Input} {c : Cursor} (v : Valid db xs c) (w : World)
include v

theorem fork (a x : Input) (fit : a.length < lengthLimit) (len : x.length < lengthLimit)
    (root : c.parent = none) (space : c.children < 4)
    (logged : db (seedInput c.current a x) = some (block w (seedInput c.current a x) 0 64)) :
    Valid db xs (split c a (forkChild w c.current a x).run.1) := by
  obtain ⟨b,l,h,u,t⟩ := v.trace
  rw [root] at h
  cases b with
  | active => contradiction
  | root =>
    let p := (forkChild w c.current a x).run.1.1
    have tag : Tagged p := by
      let s := NativeTranscript.absorb c.current 6 a x
      let seed := utf8 "classical child seed"
      exact tagged (tagged (tagged v.head 6 a x) 2 seed (littleEndian 8 64)) 3 seed
        (challengeBytes w s seed 64).run.1.1
    refine ⟨rfl,v.bound,?_,v.count,.active p a l,[],rfl,?_,HayateOperations.fork w t fit len logged⟩
    · intro y name eq
      change some (p,a) = some (y,name) at eq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
      exact ⟨tag,fit,space⟩
    simpa only [Branch.all,List.append_nil] using u

theorem finish (p : Transcript) (a : Input) (active : c.parent = some (p,a))
    (logged : db (finishInput c.current) = some (block w (finishInput c.current) 0 64)) :
    Valid db xs (join c (finishLinkedChild w p c.current a).run.1.1) := by
  obtain ⟨tag,fit,room⟩ := v.parked_ok p a active
  obtain ⟨b,l,h,u,t⟩ := v.trace
  rw [active] at h
  cases b with
  | root => contradiction
  | active y name prior =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨tagged tag 7 name (challengeBytes w c.current (utf8 "classical child finish") 64).run.1.1,
      room,by simp [join],v.count,.root,prior ++ l,rfl,u,HayateOperations.finish w t fit logged⟩

end
end FormalProof4FHE.HasteBoots.HayateFlowLinks
