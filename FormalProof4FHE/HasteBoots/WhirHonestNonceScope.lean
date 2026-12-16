module
public import FormalProof4FHE.HasteBoots.WhirHonestPhaseReplay
public import FormalProof4FHE.HasteBoots.WhirGroundQueries
public import FormalProof4FHE.HasteBoots.WhirHonestCosetFrame
public import FormalProof4FHE.HasteBoots.WhirHonestScalarFrame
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

def cleanFor (P : Input → Prop) : Observation → Prop
  | .start _ => True
  | .output x _ _ | .hash x _ => P x

variable {A B : Type}

abbrev clean := cleanFor Outside

def Safe (p : Program A) := ∀ w o, o ∈ (run p w).run.2 → clean o

def Scoped (P : Input → Prop) (p : Program A) := ∀ w o, o ∈ (run p w).run.2 → cleanFor P o

def outsideTrials (x : Input) := Outside x ∧ WhirHonestCosetFrame.clear x

abbrev Separated (p : Program A) := Scoped outsideTrials p

abbrev Guarded (p : Program A) := Scoped (fun x => outsideTrials x ∧ WhirHonestScalarFrame.clear x) p

theorem trials {p : Program A} (h : Guarded p) : Separated p := by
  intro w o m
  have ok := h w o m
  cases o with
  | start => trivial
  | output | hash => exact ok.1

theorem safe {p : Program A} (h : Separated p) : Safe p := by
  intro w o m
  have ok := h w o m
  cases o with
  | start => trivial
  | output | hash => exact ok.1


variable {P : Input → Prop}

theorem blank (a : A) : Scoped P (.pure a) := by
  intro w o mem
  cases mem

theorem chain {p : Program A} {f : A → Program B}
    (first : Scoped P p) (rest : ∀ a, Scoped P (f a)) : Scoped P (OracleProgram.bind p f) := by
  intro w o mem
  rw [OracleProgram.run_bind,ObservationReplay.run_bind,List.mem_append] at mem
  exact mem.elim (first w o) (rest _ w o)

theorem seq {p : Check A} {f : A → Check B}
    (first : Scoped P p) (rest : ∀ a, Scoped P (f a)) : Scoped P (next p f) := by
  unfold next
  apply chain first
  rintro (_|a)
  · exact blank _
  · exact rest a

theorem watched {p : Program A} (ok : Scoped P p) (f : List Observation → A → B) :
    Scoped P (WhirLookupRegistration.monitor p f) := by
  intro w o mem
  rw [WhirLookupRegistration.monitored] at mem
  exact ok w o mem

theorem logged {p : Program A} (ok : Scoped P p) : Scoped P (log p) :=
  watched ok (fun xs _ => xs)

theorem pair {p : Program A} {f : A → Program B} (first : Scoped P p) (rest : ∀ a, Scoped P (f a)) :
    Scoped P (collect p f) :=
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

theorem coset {p : Program A} (ok : Separated p) (w : World) (tr : Transcript)
    (h : tr.input.head? = some 0) (n : Nonce) (t : ℕ) :
    WhirJointQueries.queryInput (WhirJointQueries.seedPhase tr w).run.1 n t ∉
      keys (WhirLifetimeSearch.path p w) := by
  intro mem
  obtain ⟨o,m,e⟩ := List.mem_filterMap.mp mem
  have cleanInput := ok (shared w) o m
  apply WhirHonestCosetFrame.blocked tr h w n t
  cases o with
  | start => cases e
  | output x i xs | hash x xs =>
    change (if 0 < xs.length then some x else none) = some (WhirJointQueries.queryInput (WhirJointQueries.seedPhase tr w).run.1 n t) at e
    split at e
    · rw [← Option.some.inj e]
      exact cleanInput.2
    · cases e

private theorem omitKey {p : Program A} (ok : Guarded p) (w : World) (pr : Digest)
    (tag pre : Input)
    (blocked : ¬ WhirHonestScalarFrame.clear (WhirRowSearch.streamKey pr tag pre)) :
    WhirRowSearch.streamKey pr tag pre ∉ keys (WhirLifetimeSearch.path p w) := by
  intro mem
  obtain ⟨o,m,e⟩ := List.mem_filterMap.mp mem
  have cleanInput := ok (shared w) o m
  apply blocked
  cases o with
  | start => cases e
  | output x i xs | hash x xs =>
    change (if 0 < xs.length then some x else none) = some (WhirRowSearch.streamKey pr tag pre) at e
    split at e
    · rw [← Option.some.inj e]
      exact cleanInput.2
    · cases e

theorem laterFresh {p : Program A} (ok : Guarded p) (w : World) (pr : Digest)
    (tag pre : Input) (h : pre.head? = some 0) (label : WhirHonestScalarFrame.later tag) :
    WhirRowSearch.streamKey pr tag pre ∉ keys (WhirLifetimeSearch.path p w) :=
  omitKey ok w pr tag pre (WhirHonestScalarFrame.blockedFor pr tag pre h label)

theorem scalarFresh {p : Program A} (ok : Guarded p) (w : World) (pr : Digest)
    (tag pre : Input) (h : pre.head? = some 0)
    (label : tag = WhirSharedSumcheck.alphaTag ∨ tag = WhirSharedSumcheck.gammaTag) :
    WhirRowSearch.streamKey pr tag pre ∉ keys (WhirLifetimeSearch.path p w) :=
  omitKey ok w pr tag pre (WhirHonestScalarFrame.blocked pr tag pre h label)

private theorem receiptClear (xs : Input) :
    let x := utf8 "HasteBoots consumed field bytes v1" ++ xs
    outsideTrials x ∧ WhirHonestScalarFrame.clear x := by
  have h : (utf8 "HasteBoots consumed field bytes v1" ++ xs).head? ≠ some 0 :=
    fun eq => (by decide : (some (72 : Byte)) ≠ some 0) eq
  exact ⟨⟨Or.inr ⟨_,rfl⟩,Or.inl h⟩,Or.inl h⟩

private theorem field (fuel : ℕ) (tr : Transcript) (tag : Input)
    (input : P (beginField tr tag NativeFields.goldilocksModulus 4).run.1.pending.input)
    (receipt : ∀ xs, P (utf8 "HasteBoots consumed field bytes v1" ++ xs)) :
    Scoped P (NativeFieldVector.request NativeFields.goldilocksModulus fuel tr tag 4) := by
  let p := NativeFields.goldilocksModulus
  intro w o mem
  rw [NativeFieldVector.run_request] at mem
  let ph := (NativeTranscript.beginField tr tag p 4).run.1
  let st := NativeFieldVector.initial ph 4
  change o ∈ [.start ph.pending.input] ++
    ((NativeFieldVector.execute p fuel st w).2 ++
      (NativeFieldVector.finishExecute w (NativeFieldVector.execute p fuel st w).1).2) at mem
  simp only [List.mem_append,List.mem_singleton] at mem
  rcases mem with rfl | hit | hit
  · trivial
  · obtain ⟨i,xs,rfl⟩ := NativeFieldObservationScope.execute_only p fuel st w o hit
    exact input
  · unfold NativeFieldVector.finishExecute at hit
    split at hit
    · simp only [finishField,NativeTranscript.receipt,ObservationReplay.run_bind,NativeTranscript.query,WriterT.run_mk,
        CanonicalTranscriptSampler.run_pure,List.append_nil,List.mem_cons,List.not_mem_nil,or_false] at hit
      rcases hit with rfl | rfl
      · trivial
      · exact receipt _
    · cases hit

private theorem scalarScope (pr : Digest) (fuel : ℕ) (tag pre : Input)
    (input : ∀ tr : Transcript, 51 < tr.input.length →
      P (beginField tr tag NativeFields.goldilocksModulus 4).run.1.pending.input)
    (receipt : ∀ xs, P (utf8 "HasteBoots consumed field bytes v1" ++ xs)) :
    Scoped P (scalar pr fuel tag pre) := by
  unfold scalar TypedFieldRequest.extension NativeExtensionRequest.request
  apply chain
  · apply field _ _ _ _ receipt
    apply input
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

private theorem longField (tr : Transcript) (tag : Input) (long : 51 < tr.input.length) :
    outsideTrials (beginField tr tag NativeFields.goldilocksModulus 4).run.1.pending.input := by
  refine ⟨Or.inl ?_,WhirHonestCosetFrame.field tr tag 4⟩
  change 51 < (tr.input ++ _).length
  rw [List.length_append]
  omega

theorem draw (pr : Digest) (fuel : ℕ) (tag pre : Input) : Separated (scalar pr fuel tag pre) :=
  scalarScope pr fuel tag pre (fun tr => longField tr tag) (fun xs => (receiptClear xs).1)

theorem guardedDraw (pr : Digest) (fuel : ℕ) (tag pre : Input)
    (h : WhirHonestScalarFrame.allowed tag) : Guarded (scalar pr fuel tag pre) :=
  scalarScope pr fuel tag pre (fun tr long =>
    ⟨longField tr tag long,WhirHonestScalarFrame.field tr tag h⟩) receiptClear

theorem child (pr : Digest) (p : WhirDeltaParent.Parent) :
    Guarded (WhirDeltaExecution.beginChild pr p) := by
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
  · refine ⟨⟨Or.inl ?_,WhirHonestCosetFrame.child _⟩,WhirHonestScalarFrame.child _⟩
    simp only [absorb,List.length_append,TranscriptFrame.encode_length,len]
    omega
  · trivial
  · refine ⟨⟨Or.inl ?_,WhirHonestCosetFrame.checkpoint _⟩,WhirHonestScalarFrame.checkpoint _⟩
    simp only [absorb,List.length_append,TranscriptFrame.encode_length,len]
    omega
  · trivial
  · trivial
  · exact receiptClear _

end
end FormalProof4FHE.HasteBoots.WhirHonestNonceScope
