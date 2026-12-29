module
public import FormalProof4FHE.HasteBoots.HayateAnswers
import all Init.Data.String.Defs

@[expose] public section
/-!
# The tuple hash and first reciprocal on the native transcript

The arithmetic that builds the lookup table makes no transcript
calls. The receipt and scalar prelude between these draws are
ineffective frames. This argument allows a variable number of
raw reads for both draws and an unrestricted suffix after a retry.
-/
namespace FormalProof4FHE.HasteBoots.HayateTuplePair

open InputIndexedOracle (Input World Byte bytes block)
open NativeTranscript (Transcript utf8 receipt finishField challengeBytes)
open TranscriptFrame (Frame encode encodeMany decodeAll lengthLimit)
open NativeFieldVector (State Status)
open NativeFieldAssembly (coefficients assemble)
open NativeUsizeMessage (Usize)
open HayateCollector (prime)
open HayateTypedInput (prepare pre last suffix query matchesDraw)
open HayateDrawPlan (Kind Draw base scalar index)
open HayateDrawSizes (Fits)
open HayateFieldRequest (address record status)
open HayateReply (Available)
open HayateProfiles (Tape)
open HayateGoldSix (basis)
open HayateByteDomain (D left)
open HayateArchive (book calls table flagged)
open HayateRetries (Early)
open OracleProgram (run)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 23000

open HayateGoldSix (K)
open HayateLookup (Rows rejected)
open HayateFramed (adjacent)
open HayateRetries (Returned Break)
open HayateDomains (framed)
open HayateChildren (effective)
open TranscriptFrame (Valid)

def first := "extension tuple hash challenge"
def second := "extension tuple reciprocal challenge"

def Got (w : World) (s : Transcript) (name : String) (z : Transcript) (y : K) :=
  ∃ (fuel : ℕ) (r : State) (len : r.values.length = 1*6),
    (run (TypedFieldRequest.extension prime 6 7 fuel s .scalar (utf8 name) 1) w).run.1 =
      Status.finished r z ∧ y = assemble basis 1 r.values len 0

variable {w : World} {s z t : Transcript} {name : String} {u v : K}

theorem returned (got : Got w s name z u) : Returned w (query s (scalar name)) u := by
  obtain ⟨f,r,len,e,g⟩ := got
  exact ⟨prepare s .extension,utf8 name,f,r,z,len,rfl,e,g⟩

theorem after (got : Got w s name z u) :
    ∃ raw, z.input = query s (scalar name) ++ encode ⟨5,utf8 name,(receipt w raw).run.1⟩ := by
  obtain ⟨f,r,_,e,_⟩ := got
  let a := utf8 name
  let b := prepare s .extension
  have eq : (record w b a (1*6) f).1 = .finished r z := e
  have hr := congrArg NativeFieldVector.stateOf eq
  simp only [record,NativeFieldVector.run_request,NativeFieldVector.driveExecute,
    NativeFieldVector.finish_state] at hr
  have header := NativeFieldVector.header_preserved prime f
    (NativeFieldVector.initial (HayateFieldRequest.phase b a (1*6)) (1*6)) w
  unfold HayateFieldRequest.phase at header
  rw [show _ = r from hr] at header
  rw [NativeFieldVector.request_finished_parent prime f b a (1*6) w r z eq]
  refine ⟨r.phase.consumed,?_⟩
  change r.phase.pending.input ++ encode ⟨5,r.phase.label,_⟩ = _
  rw [header.1,header.2]
  rfl

def received (w : World) (raw : Input) : Frame := ⟨5,utf8 first,(receipt w raw).run.1⟩

theorem valid (w : World) (raw : Input) : Valid (received w raw) :=
  ⟨by change (utf8 first).length < lengthLimit; decide +kernel,
    by change (receipt w raw).run.1.length < lengthLimit; rw [NativeTranscript.receipt_length]; decide⟩

theorem pair (ok : framed s) (got : Got w s first z u) :
    adjacent (query s (scalar first)) (query z (scalar second)) := by
  let a := last (utf8 first) .extension
  let b := last (utf8 second) .extension
  obtain ⟨fs,parsed⟩ := HayateTypedInput.recognized s ok (scalar first)
    (by change (utf8 first).length < lengthLimit; decide +kernel)
  change decodeAll _ = some (fs ++ (pre .extension ++ [a])) at parsed
  rw [← List.append_assoc] at parsed
  obtain ⟨raw,endInput⟩ := after got
  let mid := received w raw :: pre .extension
  refine ⟨fs ++ pre .extension,mid,a,b,by decide +kernel,?_,parsed,?_⟩
  · intro f hf
    simp only [mid,pre,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl <;> exact Bool.false_ne_true
  have hs := TranscriptFrame.decodeAll_sound _ _ parsed
  apply (TranscriptFrame.decodeAll_eq_some_iff _ _).mpr
  constructor
  · intro f hf
    rcases List.mem_append.mp hf with h|h
    · rcases List.mem_append.mp h with h|h
      · exact hs.1 f h
      rcases List.mem_cons.mp h with rfl|h
      · exact valid w raw
      exact HayateTypedInput.validPre _ _ h
    rw [List.mem_singleton.mp h]
    exact HayateTypedInput.validLast _ (by decide +kernel) _
  rw [HayateTypedInput.encoded,endInput,hs.2,HayateDomains.snoc,
    HayateTypedInput.appendMany,HayateTypedInput.suffix,HayateDomains.snoc]
  simp only [mid,HayateTypedInput.appendMany,encodeMany,List.append_assoc,List.append_nil]
  rfl

theorem retry {n d m : ℕ} (a b : List Bool) (ds : List (D n)) {x y : D n}
    (one : Early a b ds x) (two : Early a b ds y)
    (ok : framed s) (ex : left n x = query s (scalar first)) (ey : left n y = query z (scalar second))
    (gu : Got w s first z u) (gv : Got w z second t v)
    {T : Rows K m d} (cols : d ≤ 2) (legal : ∀ k l, HayateStops.small (T k l))
    (hit : rejected T u v) : Break w a b ds := by
  apply HayateRetries.reciprocal _ _ _ _ one two _ _ _ cols legal hit
  · rw [ex,ey]; exact pair ok gu
  · rw [ex]; exact returned gu
  · rw [ey]; exact returned gv

end
end FormalProof4FHE.HasteBoots.HayateTuplePair
