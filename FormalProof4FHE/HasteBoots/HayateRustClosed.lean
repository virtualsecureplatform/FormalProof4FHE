module
public import FormalProof4FHE.HasteBoots.HayateRustFrames
public import FormalProof4FHE.HasteBoots.HayateTerminalMessages

@[expose] public section
/-!
# Child receipts in subsequent challenges

A finish request adds exactly its returned digest to the parent's
history. Each subsequent command preserves this prefix, even through
another fork. The log recovers the same child input at the old index
under the collision condition.
-/
namespace FormalProof4FHE.HasteBoots.HayateRustClosed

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


open HayateRustFrames (values outer held Quoted Suspended field_valid received)
open HayateHistory (Mark scan Recorded)
open HayateAncestry (finishInput)

def receipts (s : Transcript) := (scan (frames s.input)).filterMap Sum.getRight?
def closed (p : Cursor) := receipts (outer p)

theorem scan_prefix {u v : List Frame} (h : u <+: v) :
    (scan u).filterMap Sum.getRight? <+: (scan v).filterMap Sum.getRight? := by
  obtain ⟨l,rfl⟩ := h
  induction l using List.reverseRecOn with
  | nil => rw [List.append_nil]
  | append_singleton l f ih =>
    rw [← List.append_assoc,HayateHistory.snoc,List.filterMap_append]
    exact ih.trans (List.prefix_append _ _)

theorem expanded (d : decoded s.input) (ok : TranscriptFrame.Valid ⟨i,a,b⟩) :
    decoded (absorb s i a b).input ∧ frames s.input <+: frames (absorb s i a b).input := by
  obtain ⟨valid,added⟩ := HayateParent.next d ok
  exact ⟨valid,by rw [added]; exact List.prefix_append _ _⟩

theorem more (d : decoded s.input) (ok : TranscriptFrame.Valid ⟨i,a,b⟩) :
    decoded (absorb s i a b).input ∧ receipts s <+: receipts (absorb s i a b) := by
  obtain ⟨valid,added⟩ := expanded d ok
  exact ⟨valid,scan_prefix added⟩

theorem request (d : decoded s.input) (fit : a.length < lengthLimit)
    (n : Nat) (len : n < lengthLimit) (w : World) :
    let v := (NativeTranscript.challengeBytes w s a n).run.1.2
    decoded v.input ∧ frames s.input <+: frames v.input := by
  have ask : TranscriptFrame.Valid ⟨2,a,littleEndian 8 n⟩ :=
    ⟨fit,by rw [TranscriptFrame.littleEndian_length];decide⟩
  have reply : TranscriptFrame.Valid ⟨3,a,(NativeTranscript.challengeBytes w s a n).run.1.1⟩ :=
    ⟨fit,by rw [NativeTranscript.challenge_length];exact len⟩
  obtain ⟨front,f⟩ := expanded d ask
  obtain ⟨back,g⟩ := expanded front reply
  exact ⟨back,f.trans g⟩

theorem extends_frames {t : Token} (event : Event w p t q xs) (init : held p) :
    held q ∧ frames (outer p).input <+: frames (outer q).input ∧ p.children ≤ q.children := by
  obtain ⟨dec,size⟩ := init
  cases event with
  | hash | parent | snapshot => exact ⟨⟨dec,size⟩,List.prefix_refl _,le_rfl⟩
  | append a x fit len =>
    have parent : (HayateFlow.message p a x).parent = p.parent := rfl
    refine ⟨⟨?_,size⟩,?_,le_rfl⟩ <;> unfold outer at * <;> rw [parent] <;>
      cases e : p.parent <;> rw [e] at dec
    · exact (expanded (s := p.current) (i := 1) (a := a) (b := x) dec ⟨fit,len⟩).1
    · exact dec
    · exact (expanded (s := p.current) (i := 1) (a := a) (b := x) dec ⟨fit,len⟩).2
  | bytes a n fit len _ =>
    have step := fun (d : decoded p.current.input) => request (s := p.current) d fit n len w
    refine ⟨⟨?_,size⟩,?_,le_rfl⟩ <;> unfold outer at * <;>
      simp only [HayateFlow.drawn] <;> cases e : p.parent <;> rw [e] at dec
    · exact (step dec).1
    · exact dec
    · exact (step dec).2
  | field a n z fit _ _ read =>
    have step (d : decoded p.current.input) :
        let v := (finishField w z.phase).run.1
        decoded v.input ∧ frames p.current.input <+: frames v.input := by
      rw [received p.current read]
      obtain ⟨front,f⟩ := expanded (s := p.current) d (field_valid fit n)
      obtain ⟨back,g⟩ := expanded (i := 5) (a := a)
        (b := (NativeTranscript.receipt w z.phase.consumed).run.1) front
        ⟨fit,by rw [NativeTranscript.receipt_length];decide⟩
      exact ⟨back,f.trans g⟩
    refine ⟨⟨?_,size⟩,?_,le_rfl⟩ <;> unfold outer at * <;>
      simp only [HayateFlow.drawn] <;> cases e : p.parent <;> rw [e] at dec
    · exact (step dec).1
    · exact dec
    · exact (step dec).2
  | fork a x fit len top _ =>
    have eq : outer p = p.current := by rw [outer,top]
    rw [eq] at dec ⊢
    obtain ⟨front,f⟩ := expanded (i := 6) (a := a) (b := x) dec ⟨fit,len⟩
    obtain ⟨back,g⟩ := request front (a := utf8 "classical child seed")
      (by decide +kernel) 64 (by decide) w
    refine ⟨⟨back,?_⟩,f.trans g,le_rfl⟩
    intro u b e
    cases e
    exact fit
  | finish u a active =>
    have eq : outer p = u := by rw [outer,active]
    rw [eq] at dec ⊢
    have legal : TranscriptFrame.Valid ⟨7,a,
        (NativeTranscript.challengeBytes w p.current (utf8 "classical child finish") 64).run.1.1⟩ :=
      ⟨size _ _ active,by rw [NativeTranscript.challenge_length];decide⟩
    obtain ⟨pass,h⟩ := expanded dec legal
    exact ⟨⟨pass,fun _ _ h => by contradiction⟩,h,Nat.le_succ _⟩

theorem growth {t : Token} (event : Event w p t q xs) (init : held p) :
    held q ∧ closed p <+: closed q ∧ p.children ≤ q.children := by
  obtain ⟨h,inc,le⟩ := extends_frames event init
  exact ⟨h,scan_prefix inc,le⟩

theorem earlier {ts : List Token} (h : Trace w p ts q xs) (init : held p) :
    frames (outer p).input <+: frames (outer q).input := by
  induction h with
  | nil => exact List.prefix_refl _
  | cons call _ ih =>
    obtain ⟨next,one,_⟩ := extends_frames call init
    exact one.trans (ih next)

theorem preserved {ts : List Token} (h : Trace w p ts q xs) (init : held p) :
    closed p <+: closed q ∧ p.children ≤ q.children := by
  induction h with
  | nil => exact ⟨List.prefix_refl _,le_rfl⟩
  | cons call _ ih =>
    obtain ⟨next,one,le⟩ := growth call init
    obtain ⟨two,later⟩ := ih next
    exact ⟨one.trans two,le.trans later⟩
theorem cost (ms : List Mark) :
    (ms.filterMap Sum.getRight?).length = HayateHistory.cost ms := by
  induction ms with
  | nil => rfl
  | cons m ms ih => cases m <;>
      simp [List.filterMap_cons,Sum.getRight?,HayateHistory.cost,ih,Nat.add_comm]

theorem counted (legal : Valid cache xs p) : (closed p).length = p.children := by
  obtain ⟨br,l,parked,_,ok⟩ := legal.trace
  rw [closed,receipts,cost,outer,← parked]
  cases br with
  | root =>
    obtain ⟨_,parent⟩ := ok
    exact parent.count
  | active =>
    obtain ⟨_,parent,_⟩ := ok
    exact parent.count

theorem issued {ys : List Input} (legal : Valid cache xs p)
    (ev : Event w p .finish q ys) :
    ys = [finishInput p.current] ∧ q.children = p.children+1 ∧
    (closed q)[p.children]? = some (block w (finishInput p.current) 0 64) := by
  cases ev with
  | finish u a active =>
    refine ⟨rfl,rfl,?_⟩
    have eq : outer p = u := by rw [outer,active]
    have size := (legal.parked_ok _ _ active).2.1
    have len : (receipts u).length = p.children := by rw [← eq];exact counted legal
    have dec : decoded u.input := by
      obtain ⟨br,l,parked,_,ok⟩ := legal.trace
      rw [active] at parked
      cases br with
      | root => contradiction
      | active =>
        cases parked
        obtain ⟨_,parent,_⟩ := ok
        exact parent.valid
    let d := block w (finishInput p.current) 0 64
    have legal' : TranscriptFrame.Valid ⟨7,a,List.ofFn d⟩ :=
      ⟨size,by rw [List.length_ofFn];decide⟩
    change (receipts (absorb u 7 a (List.ofFn d)))[p.children]? = some d
    unfold receipts at *
    rw [(HayateParent.next dec legal').2,HayateHistory.closed,List.filterMap_append,
      List.getElem?_append_right (le_of_eq len),len,Nat.sub_self]
    rfl

theorem same_index {ms : List Mark} {es : List HayateHistory.Event} {d : Digest}
    (rec' : Recorded cache ms es) (free : ¬ Collision cache)
    (found : cache a = some d) (atN : (ms.filterMap Sum.getRight?)[n]? = some d) :
    (es.filterMap Sum.getRight?)[n]? = some a := by
  induction rec' generalizing n with
  | nil => simp at atN
  | cons h _ ih =>
    cases h with
    | same => exact ih atN
    | @found b dig hb =>
      cases n with
      | zero =>
        have eq : dig = d := Option.some.inj atN
        have same : b = a := by
          by_contra ne
          exact free ⟨b,a,d,ne,hb.trans (congrArg some eq),found⟩
        exact congrArg some same
      | succ n => exact ih (n := n) atN

theorem transfer {ds es : List Digest} {d : Digest} (sub : ds <+: es)
    (atN : ds[n]? = some d) : es[n]? = some d := by
  obtain ⟨us,rfl⟩ := sub
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp atN).choose,atN]

theorem finish_fields (dec : decoded s.input) :
    fields label (frames (finishInput s)) = values label s := by
  have ok : TranscriptFrame.Valid ⟨2,utf8 "classical child finish",littleEndian 8 64⟩ :=
    ⟨by decide +kernel,by rw [TranscriptFrame.littleEndian_length];decide⟩
  exact HayateRustFrames.values_skip dec ok (by decide) label
open HayateRustFrames (pending typed)

def Occurs (cache : Cache) (s : Transcript) (n : Nat) (ds : List Digest) :=
  ∃ d, ds[n]? = some d ∧ cache (finishInput s) = some d

theorem Occurs.later {ds es : List Digest} (h : Occurs cache s n ds) (sub : ds <+: es) :
    Occurs cache s n es := by
  obtain ⟨d,pos,ok⟩ := h
  exact ⟨d,transfer sub pos,ok⟩

theorem receipt {es : List HayateHistory.Event}
    (base : Suspended w cache prior a b es) (free : ¬ Collision cache)
    (parent : decoded prior.input) (fit : a.length < lengthLimit) (bound : b.length < lengthLimit)
    (paid : Occurs cache t n (receipts prior)) :
    (es.filterMap Sum.getRight?)[n]? = some (finishInput t) := by
  have first : TranscriptFrame.Valid ⟨6,a,b⟩ := ⟨fit,bound⟩
  have second : TranscriptFrame.Valid ⟨2,utf8 "classical child seed",littleEndian 8 64⟩ :=
    ⟨by decide +kernel,by rw [TranscriptFrame.littleEndian_length];decide⟩
  obtain ⟨ok,pre⟩ := more parent first
  obtain ⟨d,pos,logged⟩ := paid.later (pre.trans (more ok second).2)
  exact same_index base.recorded free logged pos

theorem recover {es : List HayateHistory.Event} {z : Page} {lift : Bool}
    (base : Suspended w cache prior a b es) (free : ¬ Collision cache)
    (parent : decoded prior.input) (fit : a.length < lengthLimit) (bound : b.length < lengthLimit)
    (paid : Occurs cache t (if lift then 0 else 2) (receipts prior))
    (head : Quoted w prior a b s) (size : c.length < lengthLimit) (n : ℕ)
    (page : (HayateHistory.read (pending (typed s) c n).input).read cache = some z) :
    HayateTerminalMessages.finished z lift = frames (finishInput t) := by
  obtain ⟨header,_⟩ := head.request size n
  have read := HayateHistory.child free (HayateChild.header header).2
    (HasHeader.quote header) base.logged base.recorded base.limit
  cases Option.some.inj (page.symm.trans read)
  unfold HayateTerminalMessages.finished
  simp only [receipt base free parent fit bound paid,Option.map_some,Option.getD_some]
end
end FormalProof4FHE.HasteBoots.HayateRustClosed
