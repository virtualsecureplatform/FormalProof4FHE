module
public import FormalProof4FHE.HasteBoots.HayateRustFrames
public import FormalProof4FHE.HasteBoots.HayateRustChannel

@[expose] public section
/-!
# Messages visible at each opening draw

An entry of the script records the optional application message
immediately before a draw. Typed preambles and field receipts are
accounted for by the frame lemmas. The observation for a draw is
taken on its request, before its reply is absorbed.
-/
namespace FormalProof4FHE.HasteBoots.HayateRustMessages

open InputIndexedOracle (World Input)
open HayateRustFrames (CleanLabel Quoted Suspended values pending typed field_valid)
open NativeTranscript (Transcript utf8 challengeBytes requestInput finishField appendBytes)
open HayatePayload (fields parent child)
open HayateHistory (Page)
open WhirMultiProof (Cache Collision)
open TranscriptFrame (lengthLimit littleEndian)
open NativeChildSeedView (HasHeader)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 22000

abbrev Note := Option (Input × Input)
def publish (name : String) (payload : Input) : Note := some (utf8 name,payload)

def select (name : String) : Note → Option Input
  | none => none
  | some (label,message) => if label = utf8 name then some message else none

def printed (name : String) (messages : List Note) := messages.filterMap (select name)

def Exposed (s : Transcript) (msgs : List Note) (z : Page) (i : Nat) :=
  ∀ tag, CleanLabel tag →
    fields tag (child z) = values tag s ++ printed tag (msgs.take (i+1))

def Journal (w : World) (s t : Transcript) (msgs : List Note) (xs : List Input) :=
  msgs.length = xs.length ∧
  ∀ {prior a b}, Quoted w prior a b s →
    Quoted w prior a b t ∧
    (∀ tag, CleanLabel tag → values tag t = values tag s ++ printed tag msgs) ∧
    ∀ {cache events}, Suspended w cache prior a b events → ¬ Collision cache →
    ∀ {i addr}, xs[i]? = some addr → ∃ z,
      (HayateHistory.read addr).read cache = some z ∧
      (∀ tag, fields tag (parent z) = values tag prior) ∧ Exposed s msgs z i

variable {w : World} {s t u prior : Transcript} {a b c d : Input} {i n : Nat}
    {xs ys : List Input} {ms ns : List Note} {h : NativeFieldVector.State}

theorem printed_append (tag : String) (ms ns : List Note) :
    printed tag (ms ++ ns) = printed tag ms ++ printed tag ns :=
  List.filterMap_append

theorem quiet (w : World) (s : Transcript) : Journal w s s [] [] := by
  refine ⟨rfl,fun q => ⟨q,fun tag _ => (List.append_nil _).symm,?_⟩⟩
  intro cache es _ _ i x bad
  simp at bad

theorem Journal.join (l : Journal w s t ms xs) (r : Journal w t u ns ys) :
    Journal w s u (ms ++ ns) (xs ++ ys) := by
  refine ⟨by simp only [List.length_append,l.1,r.1],?_⟩
  intro prior a b q
  obtain ⟨first,one,early⟩ := l.2 q
  obtain ⟨last,two,late⟩ := r.2 first
  refine ⟨last,?_,?_⟩
  · intro tag ok
    rw [two tag ok,one tag ok,printed_append,List.append_assoc]
  intro cache events old free i x read
  by_cases hi : i < xs.length
  · rw [List.getElem?_append_left hi] at read
    obtain ⟨z,e,p,m⟩ := early old free read
    refine ⟨z,e,p,?_⟩
    intro tag clean
    rw [List.take_append_of_le_length (by rw [l.1];omega)]
    exact m tag clean
  rw [List.getElem?_append_right (by omega)] at read
  obtain ⟨z,e,p,m⟩ := late old free read
  refine ⟨z,e,p,?_⟩
  intro tag clean
  rw [m tag clean,one tag clean,List.take_append,List.take_of_length_le (show ms.length ≤ i+1 by rw [l.1];omega),
    printed_append,l.1,List.append_assoc,show i+1-xs.length=i-xs.length+1 by omega]

theorem Journal.before {more : List Note} (fit : c.length < lengthLimit)
    (size : d.length < lengthLimit)
    (q : Journal w (appendBytes s c d) t (none::more) xs) :
    Journal w s t (some (c,d)::more) xs := by
  refine ⟨q.1,?_⟩
  intro prior a b head
  obtain ⟨last,seen,look⟩ := q.2 (head.append fit size)
  refine ⟨last,?_,?_⟩
  · intro tag clean
    rw [seen tag clean,HayateRustFrames.values_append head.decoded_input fit size]
    by_cases eq : c = utf8 tag <;> simp [printed,select,eq] <;> rfl
  intro cache events base free i x read
  obtain ⟨z,e,p,m⟩ := look base free read
  refine ⟨z,e,p,?_⟩
  intro tag clean
  rw [m tag clean,HayateRustFrames.values_append head.decoded_input fit size]
  by_cases eq : c = utf8 tag <;> simp [printed,select,eq] <;> rfl
theorem field (fit : c.length < lengthLimit)
    (ok : HayateStreamField.read w (typed s) c 6 = some h) :
    Journal w s (finishField w h.phase).run.1 [none]
      [HayateFieldRequest.address (typed s) c 6] := by
  refine ⟨rfl,?_⟩
  intro prior a b q
  obtain ⟨req,skip⟩ := q.request fit 6
  have valid : TranscriptFrame.Valid
      ⟨5,c,(NativeTranscript.receipt w h.phase.consumed).run.1⟩ :=
    ⟨fit,by rw [NativeTranscript.receipt_length];decide⟩
  refine ⟨?_,?_,?_⟩
  · rw [HayateRustFrames.received _ ok]
    exact HasHeader.absorb req _ _ _ valid
  · intro tag clean
    rw [HayateRustFrames.received _ ok]
    exact (HayateRustFrames.values_skip req.decoded_input valid (by decide) tag).trans
      ((skip tag clean).trans (List.append_nil _).symm)
  intro cache events base free i x read
  cases i with
  | succ j => simp at read
  | zero =>
    cases Option.some.inj read
    obtain ⟨z,d,e,m⟩ := base.page free q fit 6
    exact ⟨z,d,e,fun tag clean => (m tag clean).trans (List.append_nil _).symm⟩

theorem bytes (w : World) (s : Transcript) (fit : c.length < lengthLimit)
    (len : n < lengthLimit) :
    Journal w s (challengeBytes w s c n).run.1.2 [none] [requestInput s c n] := by
  refine ⟨rfl,?_⟩
  intro prior a b q
  have legal : TranscriptFrame.Valid ⟨2,c,littleEndian 8 n⟩ :=
    ⟨fit,by rw [TranscriptFrame.littleEndian_length];decide⟩
  have head := HasHeader.absorb q _ _ _ legal
  have valid : TranscriptFrame.Valid ⟨3,c,(challengeBytes w s c n).run.1.1⟩ :=
    ⟨fit,by rw [NativeTranscript.challenge_length];exact len⟩
  refine ⟨HasHeader.absorb head _ _ _ valid,?_,?_⟩
  · intro tag _
    exact ((HayateRustFrames.kept_bytes w q.decoded_input fit _ len).2 tag).trans
      (List.append_nil _).symm
  intro cache events base free i x read
  cases i with
  | succ j => simp at read
  | zero =>
    cases Option.some.inj read
    have eq := HayateHistory.child free (HayateChild.header head).2
      (HasHeader.quote head) base.logged base.recorded base.limit
    refine ⟨_,eq,base.past,?_⟩
    intro tag _
    exact (HayateRustFrames.values_skip q.decoded_input legal (by decide) tag).trans
      (List.append_nil _).symm
open HayateRustChannel (Channel Batch Reader)
open HayateLeaves (Sextic)
variable {A : Type} {r : Channel A} {ps : List A} {rs : List Reader} {zs : List Sextic}

def series (r : Channel A) : Nat → List A → List Note
  | _, [] => []
  | i, p::rest => publish r.post (r.payload i p) :: series r (i+1) rest

theorem from_batch (h : Batch w r i s ps zs t rs) :
    Journal w s t (series r i ps) (rs.map Prod.fst) := by
  induction h with
  | nil => exact quiet w _
  | @cons i s ps zs t rs p z read _ ih =>
    have go := (field (s := HayateRustChannel.offered s r i p) r.label read).before
      (s := s) r.title (r.valid i p)
    exact go.join ih

theorem of_array (v : Fin n → A) (r : Channel A) (i : Nat) :
    series r i (List.ofFn v) =
      List.ofFn fun j => publish r.post (r.payload (i+j.val) (v j)) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ,List.ofFn_succ,series]
    congr 1
    rw [ih]
    congr 1
    funext j
    rw [Fin.val_succ,show i+1+j.val = i+(j.val+1) by omega]
end
end FormalProof4FHE.HasteBoots.HayateRustMessages
