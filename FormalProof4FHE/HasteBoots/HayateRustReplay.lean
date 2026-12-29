module
public import FormalProof4FHE.HasteBoots.HayateCommandRun

@[expose] public section
/-!
# Forward execution of the native verifier command program

A reached state records the chronological input list returned by the ordinary
stream verifier, including unmarked requests and field receipts. A field
command takes two steps. Local computation takes one step and makes no query.
The lemmas are independent of the code used to choose the next operation.
-/
namespace FormalProof4FHE.HasteBoots.HayateRustReplay

open InputIndexedOracle (Input World bytes)
open NativeTranscript (Transcript utf8 absorb requestInput challengeBytes forkChild finishLinkedChild
  finishField)
open NativeFieldVector (State)
open HayateFlow (Cursor Walk start message drawn receipt identity)
open HayateCommands (Mode Command Driver verifier program command get collect accept)
open HayateReaderProgram (Step)
open HayateCommandRun (begin)
open HayateCommandStep (calls)
open HayateCallList (asked)
open HayateFieldRequest (address)
open HayateXofReader (run)
open HayateAncestry (seedInput finishInput)
open NativeRootMessage (Digest)
open TranscriptFrame (lengthLimit)
open HayateDomains (framed added)
open scoped Classical
noncomputable section

set_option maxHeartbeats 1800000
set_option maxRecDepth 22000

variable {S : Type} {m i : ℕ} {p : Driver S} {app : Input}
    {w : World} {z : Digest × S} {xs : List Input} {c : Cursor} {s : S}

structure Reached (m : ℕ) (p : Driver S) (app : Input) (w : World) (z : Digest × S)
    (i : ℕ) (xs : List Input) (c : Cursor) (s : S) : Prop where
  ran : run (verifier m p) w (begin app z) i = some (.ready c s)
  history : asked (verifier m p) w (begin app z) i = xs

theorem init : Reached m p app w z 0 [] (start app z.1) z.2 := ⟨rfl,rfl⟩

theorem fixed (x : Input) (fit : x.length ≤ m) (len : ℕ) (f : Input → Mode S) :
    (get m x len f).execute w = some (f (bytes w x 0 len)) ∧ calls (get m x len f) = [x] := by
  have same : HayateWire.contents (HayateByteDomain.bounded x fit) = x := List.ofFn_get _
  unfold HayateCommands.get
  rw [dite_eq_left fit,HayateReaderProgram.fixed]
  simp only [calls,Step.ask,Option.map_some,Option.toList_some,same,Function.comp_apply,and_self]

theorem pure (t : Mode S) :
    (Step.pure (m := m) (some t)).execute w = some t ∧
    calls (Step.pure (m := m) (some t)) = [] := ⟨rfl,rfl⟩

theorem legal (h : Reached m p app w z i xs c s)
    (fit : app.length < lengthLimit) (main : app ≠ HayateChildren.app) : Walk w xs c := by
  rw [← h.history]
  exact HayateCommandRun.valid m p app fit main w z i h.ran

theorem advance {a b : Mode S} {l : List Input}
    (ran : run (verifier m p) w (begin app z) i = some a)
    (taken : (program m p i a).execute w = some b ∧ calls (program m p i a) = l) :
    run (verifier m p) w (begin app z) (i+1) = some b ∧
    asked (verifier m p) w (begin app z) (i+1) =
      asked (verifier m p) w (begin app z) i ++ l := by
  rw [asked]
  change (HayateReaderProgram.atStep (program m p) i
    (run (verifier m p) w (begin app z) i)).execute w = _ ∧ _
  rw [ran]
  exact ⟨taken.1,congrArg (fun ys => asked (verifier m p) w (begin app z) i ++ ys) taken.2⟩

theorem Reached.step (h : Reached m p app w z i xs c s)
    {u : Command S} (op : p i c s = u)
    {l : List Input} {d : Cursor} {t : S}
    (taken : (command m c u).execute w = some (.ready d t) ∧ calls (command m c u) = l) :
    Reached m p app w z (i+1) (xs ++ l) d t := by
  rw [← op] at taken
  obtain ⟨finish,log⟩ := advance (b := .ready d t) h.ran (l := l) taken
  exact ⟨finish,by rw [log,h.history]⟩


namespace Reached

variable (h : Reached m p app w z i xs c s) {t : S} {a val : Input} {n : ℕ}
include h

theorem localStep (op : p i c s = .next t) :
    Reached m p app w z (i+1) xs c t := by
  simpa using h.step op (l := []) (d := c) (t := t) (pure _)

theorem append {fit : a.length < lengthLimit} {len : val.length < lengthLimit}
    (op : p i c s = .append a val fit len t) :
    Reached m p app w z (i+1) xs (message c a val) t := by
  simpa using h.step op (l := []) (d := message c a val) (t := t) (pure _)

theorem hash {other : ¬ HayateDomains.challenge a} {f : Input → S}
    (op : p i c s = .hash a n other f) (bound : a.length ≤ m) :
    Reached m p app w z (i+1) (xs ++ [a]) c (f (bytes w a 0 n)) := by
  apply h.step op
  exact fixed _ bound _ (fun b => .ready c (f b))

theorem draw {fit : a.length < lengthLimit} {len : n < lengthLimit} {f : Input → S}
    {regular : a ≠ HayateSeeds.label ∧ a ≠ utf8 "classical child finish"}
    (op : p i c s = .bytes a n fit len regular f) (bound : (requestInput c.current a n).length ≤ m) :
    let r := (challengeBytes w c.current a n).run.1
    Reached m p app w z (i+1) (xs ++ [requestInput c.current a n]) (drawn c r.2 1) (f r.1) := by
  apply h.step op
  exact fixed _ bound n (fun b => .ready (drawn c (HayateCommands.answer c.current a n b) 1) (f b))

theorem fork {fit : a.length < lengthLimit} {len : val.length < lengthLimit}
    (op : p i c s = .fork a val fit len t) (bound : (seedInput c.current a val).length ≤ m)
    (root : c.parent = none) (space : c.children < 4) :
    Reached m p app w z (i+1) (xs ++ [seedInput c.current a val])
      (HayateFlow.split c a (forkChild w c.current a val).run.1) t := by
  apply h.step op
  rw [command,ite_eq_left (And.intro root space)]
  exact fixed _ bound 64 (fun b => .ready (HayateCommands.openChild c a val b) t)

theorem finish {parent : Transcript} (op : p i c s = .finish t)
    (bound : (finishInput c.current).length ≤ m) (active : c.parent = some (parent,a)) :
    Reached m p app w z (i+1) (xs ++ [finishInput c.current])
      (HayateFlow.join c (finishLinkedChild w parent c.current a).run.1.1) t := by
  apply h.step op
  rw [command,active]
  exact fixed _ bound 64 (fun b => .ready (HayateFlow.join c (absorb parent 7 a b)) t)

theorem field {fit : a.length < lengthLimit} {len : n ≤ 548}
    {typed : a = identity → n = 0} {f : State → S} {r : State}
    (op : p i c s = .field a n fit len typed f)
    (read : HayateStreamField.read w c.current a n = some r)
    (head : (address c.current a n).length ≤ m) (tail : (receipt r).length ≤ m) :
    Reached m p app w z (i+2) (xs ++ [address c.current a n,receipt r])
      (drawn c (finishField w r.phase).run.1 (if a = identity then 0 else 1)) (f r) := by
  let pending := Mode.pending c a n r (f r)
  have pre : (program m p i (.ready c s)).execute w = some pending ∧
      calls (program m p i (.ready c s)) = [address c.current a n] := by
    simp only [program,op,command,collect,dite_eq_left head,HayateReaderProgram.field,read,
      Option.bind_some,calls,Step.ask,Option.map_some,Option.toList_some]
    exact ⟨rfl,congrArg (fun y => [y]) (List.ofFn_get _)⟩
  obtain ⟨ran,log⟩ := advance h.ran pre
  have lifted := fixed (w := w) _ tail 64 (fun d => Mode.ready (HayateCommands.closeField c a r d) (f r))
  obtain ⟨endEq,history⟩ := advance ran (l := [receipt r])
    (b := .ready (HayateCommands.closeField c a r (bytes w (receipt r) 0 64)) (f r)) lifted
  exact ⟨endEq,by rw [history,log,h.history,List.append_assoc]; rfl⟩

end Reached


/-- Structural validity of the bytes is independent of hash collisions. -/
structure Framed (d : Cursor) : Prop where
  current : framed d.current
  parent : ∀ u a, d.parent = some (u,a) → framed u ∧ a.length < lengthLimit

theorem answered {u : Transcript} (valid : framed u) (a : Input) (n : ℕ)
    (fit : a.length < lengthLimit) (len : n < lengthLimit) :
    framed (challengeBytes w u a n).run.1.2 := by
  have h := (added (k := 2) (name := a) (value := TranscriptFrame.littleEndian 8 n)
    valid ⟨fit,by rw [TranscriptFrame.littleEndian_length]; decide⟩).1
  exact (added (k := 3) (name := a) (value := (challengeBytes w u a n).run.1.1)
    h ⟨fit,by rw [NativeTranscript.challenge_length]; exact len⟩).1

theorem structure_of_walk (walk : Walk w xs c) : Framed c := by
  induction walk with
  | begin app p fit _ =>
    exact ⟨HayateDomains.starts app p fit,fun _ _ h => by contradiction⟩
  | hash _ _ _ ih => exact ih
  | append _ _ _ fit len ih => exact ⟨HayateDomains.append ih.current fit len,ih.parent⟩
  | bytes _ a n fit len _ ih => exact ⟨answered ih.current a n fit len,ih.parent⟩
  | @field _ d _ a n r fit _ _ answer ih =>
    obtain ⟨pen,lab⟩ := HayateFlow.header answer
    have pending : framed r.phase.pending := by
      rw [pen]
      exact (added (k := 4) (name := a)
        (value := TranscriptFrame.littleEndian 16 HayateCollector.prime ++ TranscriptFrame.littleEndian 8 n)
        ih.current ⟨fit,by simp only [List.length_append,TranscriptFrame.littleEndian_length]; decide⟩).1
    exact ⟨(added (k := 5) (name := r.phase.label) (value := (NativeTranscript.receipt w
      r.phase.consumed).run.1) pending ⟨by rwa [lab],by rw [NativeTranscript.receipt_length]; decide⟩).1,
        ih.parent⟩
  | @fork _ d _ a val fit len _ _ ih =>
    let root := absorb d.current 6 a val
    let pair := (forkChild w d.current a val).run.1
    have first : framed pair.1 :=
      answered (added (k := 6) ih.current ⟨fit,len⟩).1
        (utf8 "classical child seed") 64 (by decide +kernel) (by decide)
    have zero := HayateDomains.starts (utf8 "HasteBoots framed SHAKE256 child v1")
      pair.1.profile (by decide +kernel)
    have one := HayateDomains.append (name := utf8 "child label") zero (by decide +kernel) fit
    have two := HayateDomains.append (name := utf8 "child context") one (by decide +kernel) len
    refine ⟨HayateDomains.append (name := utf8 "parent seed")
      (value := (challengeBytes w root (utf8 "classical child seed") 64).run.1.1)
      two (by decide +kernel) (by rw [NativeTranscript.challenge_length]; decide),?_⟩
    intro u b e
    change some (pair.1,a) = some (u,b) at e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj e)
    exact ⟨first,fit⟩
  | @finish _ d _ u a active ih =>
    obtain ⟨ok,fit⟩ := ih.parent u a active
    exact ⟨(added (k := 7) (name := a)
      (value := (challengeBytes w d.current (utf8 "classical child finish") 64).run.1.1)
      ok ⟨fit,by rw [NativeTranscript.challenge_length]; decide⟩).1,fun _ _ h => by contradiction⟩

def snapshot (d : Cursor) := (absorb d.current 8 (utf8 "parent checkpoint") []).input

def checkpoint (d : Cursor) (f : Input → S) : Command S :=
  if h : ¬ HayateDomains.challenge (snapshot d) then .hash (snapshot d) 64 h f else .reject

theorem Reached.checkpoint (h : Reached m p app w z i xs c s)
    (fit : app.length < lengthLimit) (main : app ≠ HayateChildren.app)
    {f : Input → S} (op : p i c s = checkpoint c f) (bound : (snapshot c).length ≤ m) :
    Reached m p app w z (i+1) (xs ++ [snapshot c]) c (f (NativeTranscript.checkpoint w c.current).run.1) := by
  have other : ¬ HayateDomains.challenge (snapshot c) :=
    HayateDomains.checkpoint (structure_of_walk (legal h fit main)).current
  rw [HayateRustReplay.checkpoint,dite_eq_left other] at op
  exact h.hash op bound


def parentCheckpoint (d : Cursor) (f : Input → S) : Command S :=
  match d.parent with
  | none => .reject
  | some (u,_) => checkpoint { d with current := u } f

theorem Reached.parentCheckpoint (h : Reached m p app w z i xs c s)
    (fit : app.length < lengthLimit) (main : app ≠ HayateChildren.app)
    {u : Transcript} {a : Input} (linked : c.parent = some (u,a))
    {f : Input → S} (op : p i c s = parentCheckpoint c f)
    (bound : (snapshot {c with current := u}).length ≤ m) :
    Reached m p app w z (i+1) (xs ++ [snapshot {c with current := u}]) c
      (f (NativeTranscript.checkpoint w u).run.1) := by
  have other : ¬ HayateDomains.challenge (snapshot {c with current := u}) :=
    HayateDomains.checkpoint ((structure_of_walk (legal h fit main)).parent _ _ linked).1
  rw [HayateRustReplay.parentCheckpoint,linked] at op
  change p i c s = HayateRustReplay.checkpoint {c with current := u} f at op
  rw [HayateRustReplay.checkpoint,dite_eq_left other] at op
  exact h.hash op bound

/-- Agreement on some finite number of output bytes per address preserves
every intermediate return value and the complete chronological input list. -/
theorem stable {T : Type} {v : HayateXofReader.Verifier m T} {t : T}
    (h : HayateFinitePath.Finite v w t i) :
    ∃ l, ∀ y k, l ≤ k → HayateFiniteRead.takeBytes m k y = HayateFiniteRead.takeBytes m k w →
      (∀ j ≤ i, run v y t j = run v w t j) ∧ asked v y t i = asked v w t i := by
  induction i with
  | zero =>
    refine ⟨0,fun _ _ _ _ => ⟨?_,rfl⟩⟩
    intro j hj
    cases Nat.eq_zero_of_le_zero hj
    rfl
  | succ i ih =>
    obtain ⟨l,a⟩ := ih (fun j hj => h j (by omega))
    obtain ⟨r,b⟩ := HayateFinitePath.stable v w t (i+1) h
    refine ⟨max l r,?_⟩
    intro y k hk e
    obtain ⟨runs,log⟩ := a y k (by omega) e
    refine ⟨?_,by rw [asked,asked,log,runs i le_rfl]⟩
    intro j hj
    rcases Nat.eq_or_lt_of_le hj with rfl|lt
    · exact b y k (by omega) e
    exact runs j (by omega)

theorem Reached.finite (h : Reached m p app w z i xs c s) :
    ∃ l, ∀ y k, l ≤ k → HayateFiniteRead.takeBytes m k y = HayateFiniteRead.takeBytes m k w →
      Reached m p app y z i xs c s := by
  have alive : run (verifier m p) w (begin app z) i ≠ none := by simp [h.ran]
  obtain ⟨l,same⟩ := stable (v := verifier m p) (HayateReaderProgram.finite _ _ _ _ alive)
  refine ⟨l,?_⟩
  intro y k hk eq
  obtain ⟨ret,log⟩ := same y k hk eq
  exact ⟨(ret i le_rfl).trans h.ran,log.trans h.history⟩

theorem Reached.chronology (h : Reached m p app w z i xs c s)
    (fit : app.length < lengthLimit) (main : app ≠ HayateChildren.app)
    (free : ¬ WhirMultiProof.Collision (HayateXofReader.old (verifier m p) w (begin app z) i)) :
    (HayateCallList.effective xs).length = c.draws ∧
    HayateChronology.Seen (HayateXofReader.old (verifier m p) w (begin app z) i)
      (HayateCallList.effective xs) := by
  have ok := HayateLedger.valid (legal h fit main) free
    (by rw [← h.history]; exact HayateCallList.logged _ _ _ _)
  exact ⟨ok.count.symm,ok.seen⟩


end
end FormalProof4FHE.HasteBoots.HayateRustReplay
