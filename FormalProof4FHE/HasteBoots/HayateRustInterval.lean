module
public import FormalProof4FHE.HasteBoots.HayateRustClosed

@[expose] public section
/-!
# Parent frames visible at a verifier request

Every effective request is taken from the current transcript. When
the verifier is in a child, the page reader follows the logged seed
back to the suspended parent. Both cases give the same list of
parent messages as the live cursor before the request.
-/
namespace FormalProof4FHE.HasteBoots.HayateRustInterval

open InputIndexedOracle (World Input)
open WhirMultiProof (Cache Collision)
open HayateFlow (Walk Cursor identity)
open HayateFlowState (Valid)
open HayateRustFrames (Quoted Suspended values outer held values_skip)
open HayateRustTokens (Token Event)
open HayateHistory (Page frames)
open HayateRustClosed (Occurs receipts closed same_index)
open HayateAncestry (finishInput)
open HayateCallList (Logged effective)
open HayateDomains (challenge)
open NativeTranscript (Transcript absorb utf8)
open TranscriptFrame (littleEndian lengthLimit)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 20000
variable {w : World} {db : Cache} {l xs : List Input} {p q : Cursor} {s : Transcript}
    {a v addr : Input} {i : Fin 9} {z : Page} {t : Token}

def Anchored (db : Cache) (w : World) (p : Cursor) :=
  p.parent = none ∨ ∃ prior a b es,
    Suspended w db prior a b es ∧ Quoted w prior a b p.current ∧
    (∀ label, values label (outer p) = values label prior) ∧
    ∃ f : TranscriptFrame.Frame, f.kind = 3 ∧
      frames (outer p).input = frames (HayateChild.seed prior a b).input ++ [f]

theorem Anchored.change {op : Transcript → Transcript}
    (h : Anchored db w p) (same : q.parent = p.parent)
    (here : q.current = op p.current)
    (next : ∀ prior a b, Quoted w prior a b p.current → Quoted w prior a b (op p.current)) :
    Anchored db w q := by
  cases e : p.parent with
  | none => exact .inl (same.trans e)
  | some x =>
    rcases h with empty|⟨prior,a,b,es,hdr,ok,eq⟩
    · rw [empty] at e; contradiction
    refine .inr ⟨prior,a,b,es,hdr,here.symm ▸ next prior a b ok,?_⟩
    unfold outer at *
    rw [same,e]
    rw [e] at eq
    exact eq
theorem anchored (walk : Walk w l p) (free : ¬ Collision db)
    (log : Logged w db l) : Anchored db w p := by
  induction walk with
  | begin => exact .inl rfl
  | hash _ _ _ ih => exact ih log.prior
  | append _ a v fit len ih =>
    exact (ih log).change (op := (NativeTranscript.appendBytes · a v)) rfl rfl
      (fun _ _ _ ok => ok.append fit len)
  | @bytes _ p _ a n fit len _ ih =>
    refine (ih log.prior).change (op := fun s =>
      (NativeTranscript.challengeBytes w s a n).run.1.2) rfl rfl ?_
    intro prior b c ok
    have inc := NativeChildSeedView.HasHeader.absorb ok 2 a (littleEndian 8 n)
      ⟨fit,by rw [TranscriptFrame.littleEndian_length];decide⟩
    exact inc.absorb 3 a (NativeTranscript.challengeBytes w p.current a n).run.1.1 ⟨fit,by rw [NativeTranscript.challenge_length];exact len⟩
  | field _ a n r fit _ _ read ih =>
    exact (ih log.prior).change (op := fun _ => (NativeTranscript.finishField w r.phase).run.1)
      rfl rfl fun _ _ _ ok => ok.field fit read
  | @fork l p past a v fit len root _ _ =>
    have ok := HayateLedger.valid past free log.prior
    have seed := HayateDomains.seed ok.input fit len
    obtain ⟨es,susp⟩ := HayateRustFrames.suspension (w := w) ok root fit len
      (log (HayateAncestry.seedInput p.current a v) (by simp) seed)
    refine .inr ⟨p.current,a,v,es,susp,
      (HayateRustFrames.initialized fit len w p.current).1,?_⟩
    have valid : HayateParent.decoded p.current.input := by
      obtain ⟨_,_,eq⟩ := ok.input
      exact (HayateParent.decoded.of eq).1
    have step := (HayateParent.next (s := p.current) (k := 6)
      (label := a) (value := v) valid ⟨fit,len⟩).1
    constructor
    · intro tag
      exact ((HayateRustFrames.kept_bytes w step (a := utf8 "classical child seed")
        (by decide +kernel) 64 (by decide)).2 tag).trans
        (values_skip valid ⟨fit,len⟩ (by decide) tag)
    have ask : HayateParent.decoded (HayateChild.seed p.current a v).input :=
      (HayateParent.next (s := absorb p.current 6 a v) (k := 2)
        (label := utf8 "classical child seed") (value := littleEndian 8 64) step
        ⟨by decide +kernel,by rw [TranscriptFrame.littleEndian_length];decide⟩).1
    let reply := (NativeTranscript.challengeBytes w (absorb p.current 6 a v)
      (utf8 "classical child seed") 64).run.1.1
    exact ⟨⟨3,utf8 "classical child seed",reply⟩,rfl,
      (HayateParent.next (s := HayateChild.seed p.current a v)
        (k := 3) (label := utf8 "classical child seed") (value := reply)
        ask ⟨by change (utf8 "classical child seed").length < lengthLimit; decide +kernel,
          by unfold reply;rw [NativeTranscript.challenge_length];decide⟩).2⟩
  | finish => exact .inl rfl
theorem strip_reply {u v : List TranscriptFrame.Frame} {t f : TranscriptFrame.Frame}
    (tag : t.kind = 1) (receipt : f.kind = 3) (pre : u ++ [t] <+: v ++ [f]) :
    u ++ [t] <+: v := by
  have len := pre.length_le
  by_cases lt : (u ++ [t]).length ≤ v.length
  · have eq : (v ++ [f]).take (u ++ [t]).length = u ++ [t] := by
      obtain ⟨_,eq⟩ := pre
      rw [← eq,List.take_left]
    rw [List.take_append_of_le_length lt] at eq
    rw [← eq]
    exact List.take_prefix _ _
  have same := pre.eq_of_length (by simp at len lt ⊢;omega)
  have last : t = f := (List.append_inj_right same (by simp at len lt;omega) |>
    List.singleton_inj.mp)
  rw [last,receipt] at tag
  contradiction

structure AtCursor (db : Cache) (p : Cursor) (z : Page) : Prop where
  atLabel : ∀ name, HayatePayload.fields name (HayatePayload.parent z) = values name (outer p)
  top : p.parent = none → HayatePayload.child z = []
  header : ∀ u (f : TranscriptFrame.Frame), f.kind = 1 →
    u ++ [f] <+: frames (outer p).input → u ++ [f] <+: HayatePayload.parent z
  completed : ∀ s n, Occurs db s n (closed p) →
    (z.events.filterMap Sum.getRight?)[n]? = some (finishInput s)

theorem located (ok : Valid db l p) (rooted : Anchored db w p)
    (free : ¬ Collision db) (fit : TranscriptFrame.Valid ⟨i,a,v⟩)
    (code : i ≠ 1) (yes : HayateChildren.effective ⟨i,a,v⟩ = true)
    (read : (HayateHistory.read (absorb p.current i a v).input).read db = some z) :
    AtCursor db p z := by
  cases e : p.parent with
  | none =>
    obtain ⟨br,keys,eq,_,pass⟩ := ok.trace
    rw [e] at eq
    cases br with
    | active => contradiction
    | root =>
      obtain ⟨_,parent⟩ := pass
      have h := parent.draw fit free ok.bound yes
      cases Option.some.inj (read.symm.trans
        (HayateHistory.parent free h.root h.done (h.count.trans_le ok.bound)))
      refine ⟨fun name => ?_,fun _ => rfl,fun u f _ sub => ?_,fun s n rec' => ?_⟩
      · rw [outer,e];exact values_skip parent.valid fit code name
      · rw [outer,e] at sub
        apply sub.trans
        change frames p.current.input <+: frames (absorb p.current i a v).input
        rw [(HayateParent.next parent.valid fit).2]
        exact List.prefix_append _ _
      · rw [closed,outer,e] at rec'
        obtain ⟨_,pos,found⟩ := rec'.later (HayateRustClosed.more parent.valid fit).2
        exact same_index h.done free found pos
  | some u =>
    rcases rooted with emp|⟨prior,b,c,es,base,hdr,same,f,kind,shape⟩
    · rw [emp] at e; contradiction
    have inc := NativeChildSeedView.HasHeader.absorb hdr _ _ _ fit
    have found := HayateHistory.child free (HayateChild.header inc).2
      (NativeChildSeedView.HasHeader.quote inc) base.logged base.recorded base.limit
    cases Option.some.inj (read.symm.trans found)
    refine ⟨fun tag => (base.past tag).trans (same tag).symm,by simp [e],
      fun u t label sub => ?_,fun s n rec' => ?_⟩
    · rw [shape] at sub
      exact strip_reply label kind sub
    · have quiet : HayateChildren.effective f ≠ true := by
        simp [HayateChildren.effective,kind]
      unfold closed receipts at rec'
      rw [shape,HayateHistory.quiet _ _ quiet (by rw [kind];decide)] at rec'
      obtain ⟨_,pos,get⟩ := rec'
      exact same_index base.recorded free get pos
theorem request (walk : Walk w l p) (free : ¬ Collision db) (log : Logged w db l)
    (step : Event w p t q xs) (hit : addr ∈ effective xs)
    (read : (HayateHistory.read addr).read db = some z) : AtCursor db p z := by
  have ok := HayateLedger.valid walk free log
  have base := anchored walk free log
  obtain ⟨mem,yes⟩ := List.mem_filter.mp hit
  have ask := of_decide_eq_true yes
  clear yes hit
  cases step with
  | hash _ no => exact False.elim (no (by rw [List.mem_singleton.mp mem] at ask; exact ask))
  | snapshot =>
    apply False.elim
    exact HayateDomains.checkpoint ok.input (by rw [List.mem_singleton.mp mem] at ask; exact ask)
  | parent s a linked =>
    apply False.elim
    have valid := (HayateRustReplay.structure_of_walk walk).parent _ _ linked
    exact HayateDomains.checkpoint valid.1 (by rw [List.mem_singleton.mp mem] at ask; exact ask)
  | append => contradiction
  | fork _ _ fit len _ _ =>
    exact False.elim (HayateDomains.seed ok.input fit len (by rw [List.mem_singleton.mp mem] at ask; exact ask))
  | finish =>
    exact False.elim (HayateDomains.finish ok.input (by rw [List.mem_singleton.mp mem] at ask; exact ask))
  | bytes a n fit _ ordinary =>
    cases List.mem_singleton.mp mem
    exact located (i := 2) (a := a) (v := littleEndian 8 n) ok base free
      ⟨fit,by rw [TranscriptFrame.littleEndian_length]; decide⟩ (by decide)
      (by simp [HayateChildren.effective,ordinary]) read
  | field a n r fit _ _ _ =>
    rcases List.mem_cons.mp mem with rfl|mem
    · have ne := (HayateDomains.field ok.input fit HayateCollector.prime n).mp ask
      exact located ok base free (HayateRustFrames.field_valid fit n) (by decide)
        (by simp [HayateChildren.effective,ne]) read
    exact False.elim (HayateDomains.receipt r.phase.consumed
      (by rw [List.mem_singleton.mp mem] at ask; exact ask))
end
end FormalProof4FHE.HasteBoots.HayateRustInterval
