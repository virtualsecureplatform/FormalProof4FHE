module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionWords
import all Init.Data.String.Defs

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionScalar
open InputIndexedOracle (Input World bytes)
open NativeTranscript (Observation)
open NativeRootMessage (Digest)
open NativeFields (goldilocksModulus)
open WhirHonestNativeReplies (bytesOf)
noncomputable section
open WhirNativeFractionMeter (Log start starts input absorbed rate blocks answers Allowed Valid Traffic)
open WhirNativeFractionWords (Words counts collected)
open WhirNativeFractionBounds (scalarStride)
open WhirHonestLoop (Run)
open WhirForkExecution (scalar)
open WhirGoldFour (K)
open NativeFieldVector (State initial execute finishExecute)
open WhirRowSearch (streamKey source)
open WhirSharedMachine (shared)
open NativeTranscript (utf8)

def response (w : World) (msg : Input) : Log :=
  [.start msg, .output msg 0 (bytes w msg 0 64)]

theorem responseLog (w : World) (msg : Input) :
    Valid (response w msg) ∧ starts (response w msg) = 1 ∧
    absorbed (response w msg) = msg.length ∧ (answers (response w msg)).length = 64 := by
  simp [response,Valid,Allowed,starts,start,absorbed,input,answers,bytesOf,InputIndexedOracle.bytes_length]

theorem closed {trials : Log} (w : World) (req tag : Input) (words : Words trials)
    (low : 4 ≤ trials.length) (high : trials.length ≤ 9)
    (width : tag.length = 34 + 8*trials.length) :
    Traffic (.start req :: (trials ++ response w tag)) 1 trials.length (req.length + 34) := by
  obtain ⟨vo,so,ao,ro⟩ := counts trials words
  obtain ⟨vr,sr,ar,rr⟩ := responseLog w tag
  refine ⟨?_,low,high,?_,?_,?_,?_⟩
  · intro e h
    rcases List.mem_cons.mp h with rfl|h
    · trivial
    exact WhirNativeFractionMeter.union vo vr e h
  · simp [response]
  · simp only [starts,List.map_cons,List.map_append,List.sum_cons,List.sum_append,start]
    change 1 + (starts trials + starts (response w tag)) = _
    rw [so,sr]
  · simp only [answers,List.flatMap_cons,List.flatMap_append,bytesOf,List.nil_append,
      List.length_append]
    change (answers trials).length + (answers (response w tag)).length = _
    rw [ro,rr]
  · simp only [absorbed,List.map_cons,List.map_append,List.sum_cons,List.sum_append,input]
    change req.length + (absorbed trials + absorbed (response w tag)) = _
    rw [ao,ar,width]
    omega

theorem keySize (pr : Digest) (tag pre : Input) :
    (streamKey pr tag pre).length = pre.length + tag.length + 1199 := by
  have step := scalarStride pr tag
  unfold WhirRowReplay.stride at step
  rw [WhirRowReplay.key_length]
  omega

theorem requests {pr : Digest} {tag pre post : Input} {v : K} {w : World} {log : Log}
    (h : Run w (scalar pr 9 tag pre) (post,v) log) :
    ∃ t, Traffic log 1 t (pre.length + tag.length + 1233) := by
  let st := initial (source pr tag pre) 4
  let s := execute goldilocksModulus 9 st (shared w)
  have run : (OracleProgram.run
      (TypedFieldRequest.extension goldilocksModulus 4 7 9 ⟨pre,pr⟩ .scalar tag 1)
      (shared w)).run =
      ((finishExecute (shared w) s.1).1,.start (streamKey pr tag pre) ::
        (s.2 ++ (finishExecute (shared w) s.1).2)) := by
    rw [TypedFieldRequest.extension,NativeExtensionRequest.request,NativeFieldVector.run_request]
    rfl
  obtain ⟨words,hi,low,len⟩ := collected 9 st (shared w)
  change Words s.2 at words
  change 4 ≤ s.1.remaining + s.2.length at low
  change s.1.phase.consumed.length = 0 + 8*s.2.length at len
  rw [Run,scalar,OracleProgram.run_bind,ObservationReplay.run_bind,run] at h
  by_cases done : s.1.remaining = 0
  · let key := utf8 "HasteBoots consumed field bytes v1" ++ s.1.phase.consumed
    have close : (NativeTranscript.finishField (shared w) s.1.phase).run.2 =
        response (shared w) key := by
      simp only [NativeTranscript.finishField,NativeTranscript.receipt,NativeTranscript.query,
        ObservationReplay.run_bind,WriterT.run_mk,CanonicalTranscriptSampler.run_pure,
        List.append_nil]
      rfl
    have eq : log = .start (streamKey pr tag pre) :: (s.2 ++ response (shared w) key) := by
      simp only [finishExecute,ite_eq_left done,WhirForkExecution.guard] at h
      split at h <;> simpa only [close,OracleProgram.run,WriterT.run_mk,List.append_nil,
        CanonicalTranscriptSampler.run_pure] using (congrArg Prod.snd h).symm
    have k : key.length = 34 + 8*s.2.length := by
      rw [show key = _ ++ s.1.phase.consumed from rfl,List.length_append,len,Nat.zero_add]
      rfl
    rw [eq]
    have charged := closed (shared w) (streamKey pr tag pre) key words (by omega) hi k
    rw [keySize] at charged
    exact ⟨_,charged⟩
  · simp only [finishExecute,ite_eq_right done] at h
    have no : (none : Option (Input × K)) = some (post,v) := congrArg Prod.fst h
    contradiction

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionScalar
