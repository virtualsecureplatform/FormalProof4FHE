module
public import FormalProof4FHE.HasteBoots.HayateAnswers
public import FormalProof4FHE.HasteBoots.HayateMessageRead
public import FormalProof4FHE.HasteBoots.HayateSumcheckScript
public import FormalProof4FHE.HasteBoots.HayateFlow

@[expose] public section
/-!
# Indexed messages and scalar extension-field challenges

A message is appended before the typed request. A reader at a given
step sees the earlier messages of this call and the current one,
so it can decode the portion of the proof required at that step.
-/
namespace FormalProof4FHE.HasteBoots.HayateRustChannel

open InputIndexedOracle (Input World)
open TranscriptFrame (Frame encodeMany decodeAll Valid lengthLimit)
open NativeTranscript (Transcript finishField appendBytes utf8)
open HayateLeaves (Sextic decode)
open HayatePayload (Stream fields atSlot)
open HayateGoldSix (K basis)
open HayateSumcheck (Message Messages Bytes)
open HayateQuantumFold (scalar)
open HayateReply (Available)
open HayateTypedInput (query prepare suffix)
open NativeFieldVector (State)
open scoped Classical

noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 22000

def reply (xs : List ℕ) : Sextic := fun i =>
  (BitVec.ofNat 64 (xs[i.val]?.getD 0)).toFin

theorem value {w : World} {s : Transcript} {a : Input} {u : HayateProfiles.Tape}
    {z : State} (seen : Available w (HayateFieldRequest.address s a 6) u)
    (read : HayateStreamField.read w s a 6 = some z) :
    decode (reply z.values) = scalar u := by
  obtain ⟨len,_,h⟩ := HayateReply.sextic w s a seen read
  apply basis.equivFun.injective
  funext i
  rw [HayateLeaves.coordinates,WhirMultiProof.baseValue]
  have same : (reply z.values i).val = (basis.equivFun (scalar u) i).val := by
    rw [h]
    simp only [reply,List.getElem?_eq_getElem (show i.val < z.values.length by omega),
      Option.getD_some]
    rfl
  rw [same,ZMod.natCast_zmod_val]

abbrev Reader := Input × Input

def reads (x : Reader) : List Input := [x.1,x.2]

structure Channel (A : Type) where
  post : String
  alpha : String
  payload : ℕ → A → Input
  title : (utf8 post).length < lengthLimit
  label : (utf8 alpha).length < lengthLimit
  valid : ∀ i p, (payload i p).length < lengthLimit
  untouched : fields post (suffix (HayateDrawPlan.scalar alpha)) = []

variable {A : Type}

def draw (r : Channel A) := HayateDrawPlan.scalar r.alpha

def offered (s : Transcript) (r : Channel A) (i : ℕ) (p : A) :=
  appendBytes s (utf8 r.post) (r.payload i p)

def prompted (s : Transcript) (r : Channel A) (i : ℕ) (p : A) :=
  prepare (offered s r i p) .extension

def request (s : Transcript) (r : Channel A) (i : ℕ) (p : A) :=
  query (offered s r i p) (draw r)

inductive Batch (w : World) (r : Channel A) : ℕ → Transcript → List A →
    List Sextic → Transcript → List Reader → Prop where
  | nil (i s) : Batch w r i s [] [] s []
  | cons {i s ps as t xs} (p : A) (z : State)
      (read : HayateStreamField.read w (prompted s r i p) (utf8 r.alpha) 6 = some z)
      (tail : Batch w r (i+1) (finishField w z.phase).run.1 ps as t xs) :
      Batch w r i s (p::ps) (reply z.values::as) t
        ((request s r i p,HayateFlow.receipt z)::xs)

variable {w : World} {r : Channel A} {i : ℕ} {s t : Transcript} {ps : List A}
    {as : List Sextic} {xs : List Reader} {k : ℕ}

theorem Batch.length (ok : Batch w r i s ps as t xs) :
    ps.length = as.length ∧ ps.length = xs.length := by
  induction ok with
  | nil => exact ⟨rfl,rfl⟩
  | cons _ _ _ _ ih => exact ⟨congrArg Nat.succ ih.1,congrArg Nat.succ ih.2⟩

theorem Batch.answers (ok : Batch w r i s ps as t xs)
    {raw : Bytes k}
    (size : k = ps.length)
    (safe : ∀ (j : Fin k) x, xs[j.val]? = some x → Available w x.1 (raw j)) :
    as.map decode = List.ofFn (fun j => scalar (raw j)) := by
  induction ok generalizing k with
  | nil => subst k; rfl
  | @cons i s ps as t xs p z read tail ih =>
    cases k with
    | zero => cases size
    | succ k =>
      have a := safe 0 (request s r i p,HayateFlow.receipt z) rfl
      have eq := value (s := prompted s r i p) (a := utf8 r.alpha) a read
      rw [List.map_cons,List.ofFn_succ,eq]
      exact congrArg _ (ih (raw := Fin.tail raw) (Nat.succ.inj size)
        (fun j x h => safe j.succ x (by simpa using h)))

def postings (r : Channel A) : ℕ → List A → List Input
  | _, [] => []
  | i, p :: ps => r.payload i p :: postings r (i+1) ps

def announced (ys : Stream) (r : Channel A) (i : ℕ) (p : A) :=
  ys ++ [HayatePayload.message r.post (r.payload i p)]

def finish (r : Channel A) (w : World) (z : State) : Frame :=
  ⟨5,utf8 r.alpha,(NativeTranscript.receipt w z.phase.consumed).run.1⟩

theorem posted_fields (ys : Stream) (r : Channel A) (i : ℕ) (p : A) :
    fields r.post (announced ys r i p) = fields r.post ys ++ [r.payload i p] := by
  simp [fields,announced,HayatePayload.message]

theorem extra_fields (r : Channel A) (ys : Stream) : fields r.post (ys ++ suffix (draw r)) = fields r.post ys := by
  have h : fields r.post (suffix (draw r)) = [] := r.untouched
  unfold fields at *
  rw [List.filterMap_append,h,List.append_nil]

theorem public_message (r : Channel A) (i : ℕ) (p : A) :
    Valid (HayatePayload.message r.post (r.payload i p)) :=
  ⟨r.title,r.valid i p⟩

theorem posted {ys : Stream} (init : decodeAll s.input = some ys) (r : Channel A) (i : ℕ) (p : A) :
    decodeAll (request s r i p) = some (announced ys r i p ++ suffix (draw r)) := by
  obtain ⟨valid,same⟩ := TranscriptFrame.decodeAll_sound _ _ init
  apply (TranscriptFrame.decodeAll_eq_some_iff ..).mpr
  refine ⟨?_,?_⟩
  · intro f hf
    rcases List.mem_append.mp hf with first|second
    · rcases List.mem_append.mp first with hx|hx
      · exact valid _ hx
      rw [List.mem_singleton.mp hx]
      exact public_message _ _ _
    rcases List.mem_append.mp second with hx|hx
    · exact HayateTypedInput.validPre _ _ hx
    rw [List.mem_singleton.mp hx]
    exact HayateTypedInput.validLast _ r.label _
  rw [request,HayateTypedInput.encoded,HayateTypedInput.appendMany,announced,HayateDomains.snoc]
  simp only [offered,appendBytes,NativeTranscript.absorb,same,HayatePayload.message]

theorem closed {ys : Stream} (init : decodeAll s.input = some ys)
    {p : A} {z : State}
    (read : HayateStreamField.read w (prompted s r i p) (utf8 r.alpha) 6 = some z) :
    decodeAll (finishField w z.phase).run.1.input =
      some (announced ys r i p ++ suffix (draw r) ++ [finish r w z]) := by
  have sent := posted init r i p
  obtain ⟨valid,same⟩ := TranscriptFrame.decodeAll_sound _ _ sent
  obtain ⟨h,h'⟩ := HayateFlow.header (c := ⟨prompted s r i p,none,0,0⟩) read
  apply (TranscriptFrame.decodeAll_eq_some_iff ..).mpr
  constructor
  · intro f hf
    rcases List.mem_append.mp hf with e|e
    · exact valid f e
    rw [List.mem_singleton.mp e]
    refine ⟨r.label,?_⟩
    change (NativeTranscript.receipt w z.phase.consumed).run.1.length < lengthLimit
    rw [NativeTranscript.receipt_length]
    decide
  · rw [HayateDomains.snoc,←same]
    change z.phase.pending.input ++ TranscriptFrame.encode
      ⟨5,z.phase.label,(NativeTranscript.receipt w z.phase.consumed).run.1⟩ = _
    rw [h,h']
    rfl

theorem after_fields (ys : Stream) (w : World) (z : State) :
    fields r.post (ys ++ suffix (draw r) ++ [finish r w z]) = fields r.post ys := by
  refine Eq.trans ?_ (extra_fields r ys)
  unfold fields
  rw [List.filterMap_append]
  simp [finish]

theorem Batch.complete (ok : Batch w r i s ps as t xs)
    {ys : Stream} (init : decodeAll s.input = some ys) :
    ∃ fs, decodeAll t.input = some fs ∧ fields r.post fs = fields r.post ys ++ postings r i ps := by
  induction ok generalizing ys with
  | nil => exact ⟨_,init,(List.append_nil _).symm⟩
  | cons _ _ read _ ih =>
    obtain ⟨fs,hf,h⟩ := ih (closed init read)
    rw [after_fields,posted_fields,List.append_assoc] at h
    exact ⟨fs,hf,h⟩

theorem Batch.prefix (ok : Batch w r i s ps as t xs)
    {ys : Stream} (init : decodeAll s.input = some ys) (j : ℕ) (x : Reader)
    (whereAt : xs[j]? = some x) :
    HayateTypedInput.matchesDraw (draw r) x.1 ∧
    ∃ fs, decodeAll x.1 = some fs ∧
      fields r.post fs = fields r.post ys ++ (postings r i ps).take (j+1) := by
  induction ok generalizing ys j with
  | nil => simp at whereAt
  | @cons i s ps as t xs p z read _ ih =>
    cases j with
    | zero =>
      cases Option.some.inj whereAt
      have h := posted init r i p
      exact ⟨⟨_,h⟩,_,h,by rw [extra_fields,posted_fields]; rfl⟩
    | succ j =>
      obtain ⟨typed,fs,hf,h⟩ := ih (closed init read) j (by simpa using whereAt)
      rw [after_fields,posted_fields,List.append_assoc] at h
      exact ⟨typed,fs,hf,h⟩

theorem postings_get {n : ℕ} (v : Fin n → A) (r : Channel A) (i : ℕ) (a : Fin n) :
    (postings r i (List.ofFn v))[a.val]? = some (r.payload (i+a.val) (v a)) := by
  induction n generalizing i with
  | zero => exact Fin.elim0 a
  | succ n ih =>
    rw [List.ofFn_succ,postings]
    cases a using Fin.cases with
    | zero => rfl
    | succ a =>
      rw [Fin.val_succ,List.getElem?_cons_succ]
      rw [show i+(a.val+1) = i+1+a.val by omega]
      exact ih (fun j => v j.succ) (i+1) a


theorem Batch.slot {v : Fin k → A}
    (ok : Batch w r 0 s (List.ofFn v) as t xs)
    {ys : Stream} (init : decodeAll s.input = some ys) (j : Fin k) (x : Reader)
    (whereAt : xs[j.val]? = some x) :
    HayateTypedInput.matchesDraw (draw r) x.1 ∧
    ∃ fs, decodeAll x.1 = some fs ∧
      ∀ a : Fin k, a.val ≤ j.val →
        (fields r.post fs)[(fields r.post ys).length+a.val]? = some (r.payload a.val (v a)) := by
  obtain ⟨typed,fs,hf,h⟩ := ok.prefix init _ _ whereAt
  refine ⟨typed,fs,hf,fun a le => ?_⟩
  rw [h,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
    List.getElem?_take_of_lt (by omega),postings_get,Nat.zero_add]

end
end FormalProof4FHE.HasteBoots.HayateRustChannel
