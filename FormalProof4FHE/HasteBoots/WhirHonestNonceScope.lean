module
public import FormalProof4FHE.HasteBoots.WhirHonestPhaseReplay
public import FormalProof4FHE.HasteBoots.WhirGroundQueries
import all Init.Data.String.Defs

@[expose] public section
/-! Isolate the nonce input domain on the shared stream. Receipt inputs
are distinguished by their prefix, even for an empty consumed string. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNonceScope
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open OracleProgram (Program run)
open WhirForkExecution (Check next scalar)
open WhirJointQueries (Seed Nonce powInput)
open WhirHonestPhaseReplay (log collect)
open WhirSharedMachine (shared)
open WhirMerkleCache (keys keyOf)
noncomputable section

def Outside (x : Input) :=
  51 < x.length ∨ ∃ ys, x = utf8 "HasteBoots consumed field bytes v1" ++ ys

def clean : Observation → Prop
  | .start _ => True
  | .output x _ _ | .hash x _ => Outside x

variable {A B : Type}

def Safe (p : Program A) := ∀ w o, o ∈ (run p w).run.2 → clean o

theorem blank (a : A) : Safe (.pure a) := by
  intro w o mem
  cases mem

theorem chain {p : Program A} {f : A → Program B}
    (first : Safe p) (rest : ∀ a, Safe (f a)) : Safe (OracleProgram.bind p f) := by
  intro w o mem
  rw [OracleProgram.run_bind,ObservationReplay.run_bind,List.mem_append] at mem
  exact mem.elim (first w o) (rest _ w o)

theorem seq {p : Check A} {f : A → Check B}
    (first : Safe p) (rest : ∀ a, Safe (f a)) : Safe (next p f) := by
  unfold next
  apply chain first
  rintro (_|a)
  · exact blank _
  · exact rest a

theorem watched {p : Program A} (ok : Safe p) (f : List Observation → A → B) :
    Safe (WhirLookupRegistration.monitor p f) := by
  intro w o mem
  rw [WhirLookupRegistration.monitored] at mem
  exact ok w o mem

theorem logged {p : Program A} (ok : Safe p) : Safe (log p) :=
  watched ok (fun xs _ => xs)

theorem pair {p : Program A} {f : A → Program B} (first : Safe p) (rest : ∀ a, Safe (f a)) :
    Safe (collect p f) :=
  chain first fun a => chain (rest a) fun _ => blank _

theorem untouched {p : Program A} (ok : Safe p) (w : World) (s : Seed)
    (len : s.1.length = 32) (n : Nonce) :
    powInput s n ∉ keys (WhirLifetimeSearch.path p w) := by
  have apart (x : Input) (h : Outside x) : x ≠ powInput s n := by
    rintro rfl
    rcases h with big | ⟨ys,eq⟩
    · rw [WhirSharedShake.short s len n] at big
      exact Nat.lt_irrefl _ big
    · have ne : (utf8 "WHIR-POW-v2").head? ≠
          (utf8 "HasteBoots consumed field bytes v1").head? := by decide +kernel
      have diff := congrArg List.head? eq
      have front (x y : Input) (h : x ≠ []) : (x ++ y).head? = x.head? :=
        by cases x with
          | nil => exact (h rfl).elim
          | cons => rfl
      rw [powInput,List.append_assoc,front (utf8 "WHIR-POW-v2") _ (by decide +kernel),
        front (utf8 "HasteBoots consumed field bytes v1") _ (by decide +kernel)] at diff
      exact ne diff
  intro mem
  obtain ⟨o,m,e⟩ := List.mem_filterMap.mp mem
  have h := ok (shared w) o m
  cases o with
  | start => cases e
  | output x i xs | hash x xs =>
    change (if 0 < xs.length then some x else none) = some (powInput s n) at e
    split at e
    · exact apart x h (Option.some.inj e)
    · cases e

private theorem field (p fuel : ℕ) (tr : Transcript) (tag : Input) (n : ℕ)
    (long : 51 < tr.input.length) : Safe (NativeFieldVector.request p fuel tr tag n) := by
  intro w o mem
  rw [NativeFieldVector.run_request] at mem
  let ph := (NativeTranscript.beginField tr tag p n).run.1
  let st := NativeFieldVector.initial ph n
  change o ∈ [.start ph.pending.input] ++
    ((NativeFieldVector.execute p fuel st w).2 ++
      (NativeFieldVector.finishExecute w (NativeFieldVector.execute p fuel st w).1).2) at mem
  simp only [List.mem_append,List.mem_singleton] at mem
  rcases mem with rfl | hit | hit
  · trivial
  · obtain ⟨i,xs,rfl⟩ := NativeFieldObservationScope.execute_only p fuel st w o hit
    left
    change 51 < (tr.input ++ _).length
    rw [List.length_append]
    omega
  · unfold NativeFieldVector.finishExecute at hit
    split at hit
    · simp only [finishField,NativeTranscript.receipt,ObservationReplay.run_bind,NativeTranscript.query,WriterT.run_mk,
        CanonicalTranscriptSampler.run_pure,List.append_nil,List.mem_cons,List.not_mem_nil,or_false] at hit
      rcases hit with rfl | rfl
      · trivial
      · exact Or.inr ⟨_,rfl⟩
    · cases hit

theorem draw (pr : Digest) (fuel : ℕ) (tag pre : Input) : Safe (scalar pr fuel tag pre) := by
  unfold scalar TypedFieldRequest.extension NativeExtensionRequest.request
  apply chain
  · apply field
    simp only [NativeExtensionRequest.prepare,TypedFieldRequest.prepare,appendBytes,absorb,
      List.length_append,TranscriptFrame.encode_length]
    have hl : (utf8 "typed request kind").length = 18 := by decide +kernel
    omega
  · intro status
    cases status with
    | suspended _ => exact blank _
    | finished st tr =>
      dsimp only
      unfold WhirForkExecution.guard
      split <;> exact blank _

theorem child (pr : Digest) (p : WhirDeltaParent.Parent) :
    Safe (WhirDeltaExecution.beginChild pr p) := by
  unfold WhirDeltaExecution.beginChild
  apply chain _ (fun _ => blank _)
  intro w o mem
  unfold WhirDeltaParent.fork at mem
  rw [TypedTranscriptChild.run_forkCore] at mem
  simp only [TypedTranscriptChild.forkCoreExecute,TypedTranscriptChild.identityExecute,
    forkChild,challengeBytes,checkpoint,finishField,NativeTranscript.receipt,NativeTranscript.query,beginField,
    ObservationReplay.run_bind,WriterT.run_mk,CanonicalTranscriptSampler.run_pure,
    List.append_nil,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,or_assoc] at mem
  have len : (WhirDeltaParent.label).length = 35 := by decide +kernel
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · trivial
  · left
    simp only [absorb,List.length_append,TranscriptFrame.encode_length,len]
    omega
  · trivial
  · left
    simp only [absorb,List.length_append,TranscriptFrame.encode_length,len]
    omega
  · trivial
  · trivial
  · exact Or.inr ⟨_,rfl⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestNonceScope
