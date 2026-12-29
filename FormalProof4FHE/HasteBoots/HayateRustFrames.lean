module
public import FormalProof4FHE.HasteBoots.HayateRustTokens
public import FormalProof4FHE.HasteBoots.HayateDeferredLayout
public import FormalProof4FHE.HasteBoots.HayateLedger

@[expose] public section
/-!
# Payloads of actual transcript frames

Keep the seed input of a fork, the precise parent before the fork
and the digest quoted by the child. This identifies the page read at
a field request and tracks the ordered payloads of selected labels.
-/
namespace FormalProof4FHE.HasteBoots.HayateRustFrames

open InputIndexedOracle (Input World block)
open NativeTranscript (Transcript utf8 absorb appendBytes forkChild finishField)
open NativeChildSeedView (HasHeader seededFrames)
open NativeRootMessage (Digest)
open TranscriptFrame (Frame lengthLimit littleEndian)
open HayateHistory (frames Page)
open HayateParent (decoded Parent)
open HayatePayload (fields)
open HayateChild (seed)
open HayateFlow (Cursor)
open HayateFlowState (Valid)
open HayateRustTokens (Token Trace Event)
open WhirMultiProof (Cache Collision)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 20000

variable {w : World} {s t prior : Transcript} {a b c d : Input} {n : ℕ}
    {cache : Cache} {r : NativeFieldVector.State} {i : Fin 9} {xs : List Input}
    {p q : Cursor} {label : String}

def values (label : String) (s : Transcript) := fields label (frames s.input)

theorem values_append (h : decoded s.input) (fit : a.length < lengthLimit)
    (bound : b.length < lengthLimit) (label : String) :
    values label (appendBytes s a b) =
      values label s ++ (if a = utf8 label then [b] else []) := by
  have added := (HayateParent.next (s := s) (k := 1) (label := a) (value := b)
    h ⟨fit,bound⟩).2
  rw [values,appendBytes,added]
  by_cases eq : a = utf8 label <;> simp [fields,values,List.filterMap_append,eq]

theorem values_skip (h : decoded s.input) (valid : TranscriptFrame.Valid ⟨i,a,b⟩)
    (skip : i ≠ 1) (label : String) :
    values label (absorb s i a b) = values label s := by
  simp [values,(HayateParent.next h valid).2,fields,List.filterMap_append,skip]

theorem field_valid (h : a.length < lengthLimit) (n : Nat) :
    TranscriptFrame.Valid ⟨4,a,littleEndian 16 HayateCollector.prime ++ littleEndian 8 n⟩ :=
  ⟨h,by simp only [List.length_append,TranscriptFrame.littleEndian_length];decide⟩

theorem received (s : Transcript) (h : HayateStreamField.read w s a n = some r) :
    (finishField w r.phase).run.1 =
      absorb (HayateFieldRequest.phase s a n).pending 5 a
        (NativeTranscript.receipt w r.phase.consumed).run.1 := by
  obtain ⟨same,lab⟩ := HayateFlow.header (c := ⟨s,none,0,0⟩) h
  change absorb r.phase.pending 5 r.phase.label _ = _
  rw [same,lab]
  rfl

theorem values_field (d : decoded s.input) (h : HayateStreamField.read w s a n = some r)
    (fit : a.length < lengthLimit) (label : String) :
    values label (finishField w r.phase).run.1 = values label s := by
  have inc := (HayateParent.next d (field_valid fit n)).1
  rw [received s h]
  exact (values_skip (i := 5) (b := (NativeTranscript.receipt w r.phase.consumed).run.1) inc
    ⟨fit,by rw [NativeTranscript.receipt_length];decide⟩
    (by decide) label).trans (values_skip d (field_valid fit n) (by decide) label)

def Quoted (w : World) (parent : Transcript) (a b : Input) (s : Transcript) :=
  HasHeader s parent.profile a b (block w (seed parent a b).input 0 64)

theorem Quoted.decoded_input (h : Quoted w prior a b s) : decoded s.input :=
  (HayateChild.header h).1

theorem Quoted.append (h : Quoted w prior a b s)
    (fit : c.length < lengthLimit) (bound : d.length < lengthLimit) :
    Quoted w prior a b (appendBytes s c d) :=
  HasHeader.absorb h 1 c d ⟨fit,bound⟩

theorem Quoted.field (h : Quoted w prior a b s) (fit : c.length < lengthLimit)
    (read : HayateStreamField.read w s c n = some r) :
    Quoted w prior a b (finishField w r.phase).run.1 := by
  rw [received s read]
  have first := HasHeader.absorb h _ _ _ (field_valid fit n)
  exact first.absorb 5 _ _ ⟨fit,by rw [NativeTranscript.receipt_length];decide⟩
def CleanLabel (name : String) : Prop :=
  utf8 "child label" ≠ utf8 name ∧ utf8 "child context" ≠ utf8 name ∧
    utf8 "parent seed" ≠ utf8 name ∧ utf8 "typed request kind" ≠ utf8 name ∧
    utf8 "field challenge kind" ≠ utf8 name ∧ utf8 "extension basis" ≠ utf8 name

theorem initialized (fit : a.length < lengthLimit) (len : b.length < lengthLimit)
    (w : World) (s : Transcript) :
    let t := (forkChild w s a b).run.1.2
    Quoted w s a b t ∧ ∀ name, CleanLabel name → values name t = [] := by
  refine ⟨NativeChildSeedView.forkChild_header w s a b fit len,?_⟩
  intro name ok
  obtain ⟨x,y,z,_⟩ := ok
  let d := block w (seed s a b).input 0 64
  have eq : (forkChild w s a b).run.1.2.input =
      TranscriptFrame.encodeMany (seededFrames s.profile a b d) :=
    NativeChildSeedView.forkChild_input _ _ _ _
  rw [values,frames,eq,TranscriptFrame.decodeAll_encodeMany _
    (NativeChildSeedView.seededFrames_valid s.profile a b d fit len)]
  simp [fields,seededFrames,x,y,z]

def SmallMessages (t : Token) : Prop :=
  match t with
  | .fork .. | .finish => False
  | .append a _ => ∀ name, CleanLabel name → a ≠ utf8 name
  | _ => True

theorem Event.small {t : Token} (h : Event w p t q xs)
    (pass : SmallMessages t) (header : Quoted w prior a b p.current) :
    Quoted w prior a b q.current ∧
    ∀ name, CleanLabel name → values name q.current = values name p.current := by
  cases h with
  | hash | parent | snapshot => exact ⟨header,fun _ _ => rfl⟩
  | fork | finish => cases pass
  | append a x fit len =>
    refine ⟨header.append fit len,?_⟩
    intro name ok
    exact (values_append header.decoded_input fit len name).trans
      (by rw [ite_eq_right (pass name ok),List.append_nil])
  | field a n z fit _ _ read =>
    exact ⟨header.field fit read,fun name _ => values_field header.decoded_input read fit name⟩
  | bytes a n fit len _ =>
    have first : TranscriptFrame.Valid ⟨2,a,littleEndian 8 n⟩ :=
      ⟨fit,by rw [TranscriptFrame.littleEndian_length];decide⟩
    have second : TranscriptFrame.Valid
        ⟨3,a,(NativeTranscript.challengeBytes w p.current a n).run.1.1⟩ :=
      ⟨fit,by rw [NativeTranscript.challenge_length];exact len⟩
    exact ⟨(HasHeader.absorb header _ _ _ first).absorb _ _ _ second,
      fun name _ => (values_skip (HayateParent.next header.decoded_input first).1 second
        (by decide) name).trans (values_skip header.decoded_input first (by decide) name)⟩

theorem untouched {ts : List Token} (h : Trace w p ts q xs)
    (pass : ∀ t ∈ ts, SmallMessages t) (header : Quoted w prior a b p.current) :
    Quoted w prior a b q.current ∧
    ∀ name, CleanLabel name → values name q.current = values name p.current := by
  induction h with
  | nil => exact ⟨header,fun _ _ => rfl⟩
  | cons call _ ih =>
    obtain ⟨next,keep⟩ := Event.small call (pass _ List.mem_cons_self) header
    obtain ⟨end',rest⟩ := ih (fun t ht => pass t (List.mem_cons_of_mem _ ht)) next
    exact ⟨end',fun name e => (rest _ e).trans (keep _ e)⟩
structure Suspended (w : World) (cache : Cache) (parent : Transcript) (a b : Input)
    (events : List HayateHistory.Event) : Prop where
  logged : cache (seed parent a b).input = some (block w (seed parent a b).input 0 64)
  recorded : HayateHistory.Recorded cache
    (HayateHistory.scan (frames (seed parent a b).input)) events
  limit : HayateHistory.cost (HayateHistory.scan (frames (seed parent a b).input)) ≤ 4
  past : ∀ name, values name (seed parent a b) = values name parent

theorem suspension (valid : Valid cache xs p) (top : p.parent = none)
    (fit : a.length < lengthLimit) (len : b.length < lengthLimit)
    (call : cache (seed p.current a b).input = some (block w (seed p.current a b).input 0 64)) :
    ∃ events, Suspended w cache p.current a b events := by
  obtain ⟨br,keys,parked,_,track⟩ := valid.trace
  rw [top] at parked
  cases br with
  | active => contradiction
  | root =>
    obtain ⟨es,pr⟩ := track
    have first : TranscriptFrame.Valid ⟨6,a,b⟩ := ⟨fit,len⟩
    have second : TranscriptFrame.Valid
        ⟨2,utf8 "classical child seed",littleEndian 8 64⟩ :=
      ⟨by decide +kernel,by rw [TranscriptFrame.littleEndian_length];decide⟩
    have front := pr.quiet first (by simp [HayateChildren.effective]) (by decide)
    have ask := front.quiet second (by simp [HayateChildren.effective,HayateSeeds.label]) (by decide)
    exact ⟨es,call,ask.done,ask.count.trans_le valid.bound,fun name =>
      (values_skip front.valid second (by decide) name).trans
        (values_skip pr.valid first (by decide) name)⟩

def pending (s : Transcript) (a : Input) (n : Nat) :=
  (HayateFieldRequest.phase s a n).pending

def typed (s : Transcript) := HayateTypedInput.prepare s .extension

theorem Quoted.request (h : Quoted w prior a b s) (fit : c.length < lengthLimit) (n : ℕ) :
    let u := pending (typed s) c n
    Quoted w prior a b u ∧
      ∀ name, CleanLabel name → values name u = values name s := by
  have pre := HayateTypedInput.validPre .extension
  have k := pre (HayateTypedInput.typed false) (by simp [HayateTypedInput.pre])
  have m := pre (HayateTypedInput.marker true) (by simp [HayateTypedInput.pre])
  have first := HasHeader.absorb h _ _ _ k
  have second := first.absorb _ _ _ m
  have last := second.absorb _ _ _ HayateTypedInput.validBasis
  refine ⟨last.absorb _ _ _ (field_valid fit n),?_⟩
  intro name clean
  obtain ⟨_,_,_,nk,nm,nb⟩ := clean
  have d₁ := (HayateChild.header first).1
  have d₂ := (HayateChild.header second).1
  have d₃ := (HayateChild.header last).1
  have once (u : Transcript) (dec : decoded u.input) (t : Frame)
      (legal : TranscriptFrame.Valid t) (ne : t.label ≠ utf8 name) :
      values name (absorb u t.kind t.label t.message) = values name u := by
    simp [values,(HayateParent.next dec (show TranscriptFrame.Valid
      ⟨t.kind,t.label,t.message⟩ from legal)).2,fields,List.filterMap_append,ne]
  exact (values_skip d₃ (field_valid fit n) (by decide) name).trans
    ((once _ d₂ _ HayateTypedInput.validBasis nb).trans
      ((once _ d₁ _ m nm).trans (once _ h.decoded_input _ k nk)))

theorem Suspended.page {es : List HayateHistory.Event}
    (base : Suspended w cache prior a b es) (free : ¬ Collision cache)
    (head : Quoted w prior a b s) (fit : c.length < lengthLimit) (n : Nat) :
    let u := pending (typed s) c n
    ∃ z, (HayateHistory.read u.input).read cache = some z ∧
      (∀ name, fields name (HayatePayload.parent z) = values name prior) ∧
      ∀ name, CleanLabel name → fields name (HayatePayload.child z) = values name s := by
  obtain ⟨header,child⟩ := head.request fit n
  have read := HayateHistory.child free (HayateChild.header header).2
    (HasHeader.quote header) base.logged base.recorded base.limit
  exact ⟨_,read,base.past,child⟩
def outer (p : Cursor) :=
  match p.parent with
  | none => p.current
  | some (u,_) => u

def held (p : Cursor) :=
  decoded (outer p).input ∧ ∀ u a, p.parent = some (u,a) → a.length < lengthLimit

theorem framed (h : HayateRustReplay.Framed p) : held p := by
  refine ⟨?_,fun u a e => (h.parent _ _ e).2⟩
  have ok : HayateDomains.framed (outer p) := by
    unfold outer
    cases e : p.parent with
    | none => exact h.current
    | some z => exact (h.parent _ _ e).1
  obtain ⟨_,_,eq⟩ := ok
  exact (decoded.of eq).1

def misses (name : String) : Token → Prop
  | .append x _ => x ≠ utf8 name
  | _ => True

theorem kept_bytes (w : World) (dec : decoded s.input) (fit : a.length < lengthLimit)
    (n : Nat) (len : n < lengthLimit) :
    let z := (NativeTranscript.challengeBytes w s a n).run.1.2
    decoded z.input ∧ ∀ name, values name z = values name s := by
  have ask : TranscriptFrame.Valid ⟨2,a,littleEndian 8 n⟩ :=
    ⟨fit,by rw [TranscriptFrame.littleEndian_length];decide⟩
  have reply : TranscriptFrame.Valid ⟨3,a,(NativeTranscript.challengeBytes w s a n).run.1.1⟩ :=
    ⟨fit,by rw [NativeTranscript.challenge_length];exact len⟩
  have front := (HayateParent.next dec ask).1
  exact ⟨(HayateParent.next front reply).1,fun name =>
    (values_skip front reply (by decide) name).trans (values_skip dec ask (by decide) name)⟩

theorem retained {t : Token} (h : Event w p t q xs) (init : held p) (miss : misses label t) :
    held q ∧ values label (outer q) = values label (outer p) := by
  obtain ⟨dec,size⟩ := init
  cases h with
  | hash | parent | snapshot => exact ⟨⟨dec,size⟩,rfl⟩
  | append a x fit len =>
    refine ⟨⟨?_,size⟩,?_⟩
    · unfold outer at *
      rw [show (HayateFlow.message p a x).parent = p.parent from rfl]
      cases e : p.parent <;> rw [e] at dec
      · exact (HayateParent.next (s := p.current) (label := a) (value := x) (k := 1)
          dec ⟨fit,len⟩).1
      · exact dec
    · unfold outer at *
      rw [show (HayateFlow.message p a x).parent = p.parent from rfl]
      cases e : p.parent
      · rw [e] at dec
        exact (values_append (s := p.current) dec fit len label).trans
          (by rw [ite_eq_right miss,List.append_nil])
      · rfl
  | bytes a n fit len _ =>
    have moved (s : Transcript) (d : Nat) : outer (HayateFlow.drawn p s d) =
        match p.parent with | none => s | some (u,_) => u := rfl
    refine ⟨⟨?_,size⟩,?_⟩ <;> rw [moved] <;> unfold outer at *
    · cases e : p.parent <;> rw [e] at dec
      · exact (kept_bytes w (s := p.current) dec fit n len).1
      · exact dec
    · cases e : p.parent
      · rw [e] at dec
        exact (kept_bytes w (s := p.current) dec fit n len).2 label
      · rfl
  | field a n z fit _ _ read =>
    have moved (s : Transcript) (d : Nat) : outer (HayateFlow.drawn p s d) =
        match p.parent with | none => s | some (u,_) => u := rfl
    refine ⟨⟨?_,size⟩,?_⟩ <;> rw [moved] <;> unfold outer at *
    · cases e : p.parent <;> rw [e] at dec
      · rw [received p.current read]
        have hd := (HayateParent.next (s := p.current) dec (field_valid fit n)).1
        exact (HayateParent.next (k := 5) (label := a)
          (value := (NativeTranscript.receipt w z.phase.consumed).run.1) hd
          ⟨fit,by rw [NativeTranscript.receipt_length];decide⟩).1
      · exact dec
    · cases e : p.parent
      · rw [e] at dec
        exact values_field dec read fit label
      · rfl
  | fork a x fit len top _ =>
    have eq : outer p = p.current := by rw [outer,top]
    rw [eq] at dec ⊢
    have f : TranscriptFrame.Valid ⟨6,a,x⟩ := ⟨fit,len⟩
    have keep := kept_bytes w (HayateParent.next dec f).1
      (a := utf8 "classical child seed") (by decide +kernel) 64 (by decide)
    refine ⟨⟨keep.1,?_⟩,(keep.2 label).trans (values_skip dec f (by decide) label)⟩
    intro u b e
    cases e
    exact fit
  | finish u a active =>
    have eq : outer p = u := by rw [outer,active]
    rw [eq] at dec ⊢
    have legal : TranscriptFrame.Valid ⟨7,a,
        (NativeTranscript.challengeBytes w p.current (utf8 "classical child finish") 64).run.1.1⟩ :=
      ⟨size _ _ active,by rw [NativeTranscript.challenge_length];decide⟩
    exact ⟨⟨(HayateParent.next dec legal).1,fun _ _ h => by contradiction⟩,
      values_skip dec legal (by decide) label⟩

theorem unchanged {ts : List Token} (h : Trace w p ts q xs)
    (init : held p) (avoid : ∀ t ∈ ts, misses label t) :
    values label (outer q) = values label (outer p) := by
  induction h with
  | nil => rfl
  | cons call _ ih =>
    obtain ⟨next,eq⟩ := retained call init (avoid _ List.mem_cons_self)
    exact (ih next fun t ht => avoid _ (List.mem_cons_of_mem _ ht)).trans eq

end
end FormalProof4FHE.HasteBoots.HayateRustFrames
