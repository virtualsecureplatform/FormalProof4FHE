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

open WhirHonestScalarFrame (frame)

/-- Reserve the stage challenge labels until the lookup producer finishes. -/
def stagePair (x : Input) :=
  (x.reverse[47]?,x.reverse[32]?) ∈
    ([(some 100,some 49),(some 101,some 49),(some 68,some 97),(some 99,some 50),
      (some 45,some 114)] : List (Option Byte × Option Byte))

def earlyLabel (tag : Input) := WhirHonestScalarFrame.allowed tag ∧ ¬ stagePair (frame tag)

def beforeStage (x : Input) := x.head? ≠ some 0 ∨ x.reverse[7]? ≠ some 4 ∨ ¬ stagePair x

abbrev Early (p : Program A) := Scoped (fun x =>
  (outsideTrials x ∧ WhirHonestScalarFrame.clear x) ∧ beforeStage x) p

theorem forget {p : Program A} (ok : Early p) : Guarded p := by
  intro w o m
  have h := ok w o m
  cases o with
  | start => trivial
  | output | hash => exact h.1

private theorem trailing (pre tag : Input) (long : 47 < (frame tag).length) :
    stagePair (pre ++ frame tag) ↔ stagePair (frame tag) := by
  unfold stagePair
  rw [List.reverse_append,List.getElem?_append_left (by simpa using long),
    List.getElem?_append_left (by simp only [List.length_reverse]; omega)]

private theorem earlyReceipt (xs : Input) :
    let x := utf8 "HasteBoots consumed field bytes v1" ++ xs
    (outsideTrials x ∧ WhirHonestScalarFrame.clear x) ∧ beforeStage x :=
  ⟨receiptClear _,Or.inl fun eq => (by decide : (some (72 : Byte)) ≠ some 0) eq⟩

theorem earlyDraw (pr : Digest) (fuel : ℕ) (tag pre : Input)
    (h : earlyLabel tag) : Early (scalar pr fuel tag pre) := by
  refine scalarScope pr fuel tag pre ?_ earlyReceipt
  intro tr long
  refine ⟨⟨longField tr tag long,WhirHonestScalarFrame.field tr tag h.1⟩,Or.inr (Or.inr ?_)⟩
  exact fun hit => h.2 ((trailing tr.input tag h.1.1).mp hit)

def reserved (tag : Input) := 47 < (frame tag).length ∧
  (frame tag).reverse[7]? = some 4 ∧ stagePair (frame tag)

theorem stageFresh {p : Program A} (ok : Early p) (w : World) (pr : Digest)
    (tag pre : Input) (head : pre.head? = some 0) (label : reserved tag) :
    WhirRowSearch.streamKey pr tag pre ∉ keys (WhirLifetimeSearch.path p w) := by
  intro mem
  obtain ⟨o,m,e⟩ := List.mem_filterMap.mp mem
  have cleanInput := ok (shared w) o m
  have h : beforeStage (WhirRowSearch.streamKey pr tag pre) := by
    cases o with
    | start => cases e
    | output x i xs | hash x xs =>
      change (if 0 < xs.length then some x else none) = some (WhirRowSearch.streamKey pr tag pre) at e
      split at e
      · rw [← Option.some.inj e]
        exact cleanInput.2
      · cases e
  let tr := NativeExtensionRequest.prepare (TypedFieldRequest.prepare ⟨pre,pr⟩ .scalar) 4 7
  change beforeStage (tr.input ++ frame tag) at h
  obtain ⟨long,count,matchTag⟩ := label
  rcases h with bad|bad|bad
  · apply bad
    cases pre with
    | nil => cases head
    | cons => exact head
  · apply bad
    rw [List.reverse_append,List.getElem?_append_left (by simp only [List.length_reverse]; omega)]
    exact count
  · exact bad ((trailing tr.input tag long).mpr matchTag)

theorem earlyChild (pr : Digest) (p : WhirDeltaParent.Parent) :
    Early (WhirDeltaExecution.beginChild pr p) := by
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
  · refine ⟨⟨⟨Or.inl ?_,WhirHonestCosetFrame.child _⟩,WhirHonestScalarFrame.child _⟩,Or.inr (Or.inl ?_)⟩
    · simp only [absorb,List.length_append,TranscriptFrame.encode_length,len]
      omega
    · unfold absorb
      rw [List.reverse_append,List.getElem?_append_left (by decide +kernel)]
      decide +kernel
  · trivial
  · refine ⟨⟨⟨Or.inl ?_,WhirHonestCosetFrame.checkpoint _⟩,WhirHonestScalarFrame.checkpoint _⟩,Or.inr (Or.inl ?_)⟩
    · simp only [absorb,List.length_append,TranscriptFrame.encode_length,len]
      omega
    · unfold absorb
      rw [List.reverse_append,List.getElem?_append_left (by decide +kernel)]
      decide +kernel
  · trivial
  · trivial
  · exact earlyReceipt _

theorem child (pr : Digest) (p : WhirDeltaParent.Parent) :
    Guarded (WhirDeltaExecution.beginChild pr p) := forget (earlyChild pr p)

end
end FormalProof4FHE.HasteBoots.WhirHonestNonceScope
