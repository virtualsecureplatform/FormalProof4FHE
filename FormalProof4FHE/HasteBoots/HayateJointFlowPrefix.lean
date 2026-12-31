module
public import FormalProof4FHE.HasteBoots.HayateJointFlowResume

@[expose] public section
/-! The prior projected seed remains in the raw history.
Dropping the public circuit offset after filtering recovers the
start and all shorter prefixes of the next role. -/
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
open HayateRustFrames (values misses)
open NativeBatch (parentLabel)
variable {L off slot : ℕ} {names : List (Outer L)}

def Aligned (L : ℕ) (enc : X ↪ Bytes) (log : Log X) (off : ℕ) (names : List (Outer L)) :=
  ∀ j key, names[j]? = some key →
    ∃ p, Journal.Written enc log (outer L key) p ∧
      (p.keys.filterMap (index (outer L))).drop off = names.take (j+1)

theorem page_prefix (list : Pages enc log (es.flatMap emit) (names.map (outer L)))
    (count : (drawLog L es).length = off) :
    Aligned L enc log off names := by
  intro j key hk
  have hx : (names.map (outer L))[j]? = some (outer L key) := by
    rw [List.getElem?_map,hk];rfl
  obtain ⟨p,written,keys⟩ := list j _ hx
  refine ⟨p,written,?_⟩
  rw [keys,List.filterMap_append,← List.map_take,NativeBatch.select_map,←count]
  exact List.drop_append_length

theorem next_offset (eq : ys = es.flatMap emit ++ names.map (outer L))
    (count : (drawLog L es).length = off) :
    let seen := ys.filterMap (index (outer L))
    seen.length = off + names.length ∧ seen.drop off = names := by
  rw [eq,List.filterMap_append,NativeBatch.select_map,←count]
  exact ⟨List.length_append,List.drop_append_length⟩

theorem through (run : Trace W x ts y xs)
    (first : Ready L enc log x off slot) (record : Logged enc log W xs)
    (endp : y.parent = none) (avoid : ∀ t ∈ ts, misses parentLabel t)
    (order : HayateCallList.effective xs = names.map (outer L)) :
    Aligned L enc log off names ∧
    (values parentLabel y.current).length = slot ∧
    ∃ es, Regular enc log y.children y.current es ∧
      (drawLog L es).length = off + names.length ∧ (drawLog L es).drop off = names := by
  obtain ⟨start,used,prior,init,count⟩ := first
  obtain ⟨pages,after,regular,keys⟩ := advanced run record start init endp
  rw [order] at pages keys
  exact ⟨page_prefix pages count,by rw [preserves run start init endp avoid,used],
    after,regular,next_offset keys count⟩

theorem offset_add {result : Digest}
    {r : ℕ} {plan : HayateReadRows.Plan r} {u : NativeBatch.Input plan}
    {pf : Vectors.Proof} {path : NativeBatch.Path W u pf s}
    (ok : NativeBatch.Fits u pf) (small : (Seed.payload.encode path.data).length < lengthLimit)
    (count : (drawLog L es).length = off + n)
    (all : names = (drawLog L es).drop off ++
      (path.requests.map Prod.fst).filterMap (index (outer L))) :
    (drawLog L (path.completed es result)).length = off + names.length := by
  rw [path.filtered ok small,all,List.length_append,List.length_append,List.length_drop,count]
  omega

end CircuitFlow

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
