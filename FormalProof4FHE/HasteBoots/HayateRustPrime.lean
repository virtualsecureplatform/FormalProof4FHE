module
public import FormalProof4FHE.HasteBoots.HayateRustMessages
public import FormalProof4FHE.HasteBoots.HayateRustRequests
public import FormalProof4FHE.HasteBoots.HayatePackedMessages

@[expose] public section

/-!
# Packed ZeroCheck on the parent transcript

A prefix of a ZeroCheck records the exact words published before each
base-field request. A successful field request reads a parent page with
the previous completed children in order.
-/
namespace FormalProof4FHE.HasteBoots.HayateRustPrime

open InputIndexedOracle (Input World)
open NativeTranscript (Transcript utf8 absorb appendBytes finishField)
open TranscriptFrame (lengthLimit)
open HayateHistory (Page)
open HayateParent (decoded)
open HayatePayload (fields parent)
open HayateFlow (Cursor)
open HayateFlowState (Valid)
open HayateRustFrames (values values_field values_append values_skip pending CleanLabel field_valid)
open HayateRustMessages (Note printed select printed_append publish)
open HayateTypedInput (prepare typed marker)
open WhirMultiProof (Cache Collision Raw raw baseValue)
open HayateAtomic (F)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 22000

variable {w : World} {s t u : Transcript} {a b : Input} {n i : ℕ}
    {cache : Cache} {r : NativeFieldVector.State} {xs ys : List Input}
    {p : Cursor} {label : String} {ms ns : List Note}

def watched (name : String) :=
  name = "packed zero first message" ∨ name = "packed round"

def typedState (s : Transcript) := prepare s (.prime 0)

theorem clean (h : watched label) : CleanLabel label := by
  rcases h with rfl|rfl <;> unfold CleanLabel <;> decide +kernel

theorem framed (h : Valid cache xs p) : decoded p.current.input := by
  obtain ⟨_,eq⟩ := h.input.2
  exact (decoded.of eq).1

theorem prepared (h : Valid cache xs p) :
    let c := HayateFlow.message
      (HayateFlow.message p (typed true).label (typed true).message)
      (marker false).label (marker false).message
    Valid cache xs c ∧ c.current = typedState p.current ∧
    ∀ l, watched l → values l c.current = values l p.current := by
  have one := h.append (typed true).label (typed true).message (by decide) (by decide)
  have two := one.append (marker false).label (marker false).message (by decide) (by decide)
  refine ⟨two,rfl,fun l watch => ?_⟩
  obtain ⟨_,_,_,t,m,_⟩ := clean watch
  change (typed true).label ≠ utf8 l at t
  change (marker false).label ≠ utf8 l at m
  have first := framed h
  have second := framed one
  rw [show (HayateFlow.message _ _ _).current =
    appendBytes _ (marker false).label (marker false).message from rfl,
    values_append second (by decide) (by decide),ite_eq_right m,List.append_nil]
  exact (values_append first (a := (typed true).label) (b := (typed true).message)
    (by decide) (by decide) l).trans (by rw [ite_eq_right t,List.append_nil])

theorem base_page (h : Valid cache xs p) (outer : p.parent = none)
    (free : ¬ Collision cache) (fit : a.length < lengthLimit)
    (regular : a ≠ HayateFlow.identity) (n : ℕ) :
    let q := pending (typedState p.current) a n
    ∃ z, (HayateHistory.read q.input).read cache = some z ∧
      z.parent = q.input ∧ z.active = none ∧
      ∀ tag, watched tag → fields tag (parent z) = values tag p.current := by
  obtain ⟨valid,eq,agree⟩ := prepared h
  obtain ⟨branch,l,park,_,trace⟩ := valid.trace
  change HayateFlow.parked branch = p.parent at park
  rw [outer] at park
  cases branch with
  | active => cases park
  | root =>
    have dec := framed valid
    rw [eq] at trace agree dec
    have updated := HayateOperations.field trace HayateCollector.prime n fit free valid.bound regular
    obtain ⟨events,history⟩ := updated
    refine ⟨_,HayateHistory.parent free history.root history.done
      (history.count.trans_le valid.bound),rfl,rfl,fun name watch => ?_⟩
    exact (values_skip dec (field_valid fit n)
      (by decide) name).trans (agree _ watch)

def Visible (s : Transcript) (ms : List Note) (i : ℕ) (z : Page) :=
  ∀ name, watched name → fields name (parent z) =
    values name s ++ printed name (ms.take (i+1))

structure Record (cache : Cache) (s t : Transcript) (ms : List Note) (xs : List Input) :
    Prop where
  count : ms.length = xs.length
  changes : ∀ name, watched name → values name t = values name s ++ printed name ms
  read : ∀ {i addr}, xs[i]? = some addr →
    ∃ z, (HayateHistory.read addr).read cache = some z ∧ z.active = none ∧ Visible s ms i z

theorem same (cache : Cache) (eq : ∀ name, watched name → values name t = values name s) :
    Record cache s t [] [] :=
  ⟨rfl,fun name ok => (eq _ ok).trans (List.append_nil _).symm,
    fun {i addr} h => by simp at h⟩

theorem Record.join (l : Record cache s t ms xs) (r : Record cache t u ns ys) :
    Record cache s u (ms ++ ns) (xs ++ ys) := by
  refine ⟨by rw [List.length_append,List.length_append,l.count,r.count],?_,?_⟩
  · intro tag ok
    rw [r.changes tag ok,l.changes tag ok,printed_append,List.append_assoc]
  intro i addr h
  by_cases hi : i < xs.length
  · rw [List.getElem?_append_left hi] at h
    obtain ⟨z,e,p,m⟩ := l.read h
    refine ⟨z,e,p,?_⟩
    intro tag ok
    rw [List.take_append_of_le_length (by rw [l.count]; omega)]
    exact m tag ok
  rw [List.getElem?_append_right (by omega)] at h
  obtain ⟨z,e,p,m⟩ := r.read h
  refine ⟨z,e,p,?_⟩
  intro tag ok
  rw [m tag ok,l.changes tag ok,List.take_append,
    List.take_of_length_le (show ms.length ≤ i+1 by rw [l.count]; omega),
    printed_append,l.count,List.append_assoc,show i+1-xs.length=i-xs.length+1 by omega]

theorem Record.before (h : Record cache t u (none::ms) xs)
    (change : ∀ name, watched name → values name t =
      values name s ++ (if a = utf8 name then [b] else [])) :
    Record cache s u (some (a,b)::ms) xs := by
  refine ⟨h.count,?_,?_⟩
  · intro tag ok
    rw [h.changes tag ok,change tag ok]
    by_cases eq : a = utf8 tag <;> simp [printed,select,eq] <;> rfl
  intro i addr read
  obtain ⟨z,e,p,m⟩ := h.read read
  refine ⟨z,e,p,?_⟩
  intro tag ok
  rw [m tag ok,change tag ok]
  by_cases eq : a = utf8 tag <;> simp [printed,select,eq] <;> rfl

theorem request (h : Valid cache xs p) (outer : p.parent = none)
    (free : ¬ Collision cache) (fit : a.length < lengthLimit)
    (regular : a ≠ HayateFlow.identity)
    (read : HayateStreamField.read w (typedState p.current) a n = some r) :
    Record cache p.current (finishField w r.phase).run.1 [none]
      [HayateFieldRequest.address (typedState p.current) a n] := by
  obtain ⟨ok,eq,agree⟩ := prepared h
  have dec := framed ok
  rw [eq] at dec agree
  refine ⟨rfl,?_,?_⟩
  · intro name watch
    rw [values_field dec read fit name,agree name watch]
    exact (List.append_nil _).symm
  intro i addr got
  have zero : i = 0 := by have := (List.getElem?_eq_some_iff.mp got).choose; simp at this; omega
  subst i
  rw [List.getElem?_cons_zero] at got
  cases got
  obtain ⟨z,hz,_,none,visible⟩ := base_page h outer free fit regular n
  exact ⟨z,hz,none,fun label ok => (visible _ ok).trans (List.append_nil _).symm⟩

def gold (x : Nat) : Raw := (BitVec.ofNat 64 x).toFin

theorem answer {tape : HayateProfiles.Tape}
    (safe : HayateReply.Available w (HayateFieldRequest.address s a n) tape)
    (count : n ≤ 548) (read : HayateStreamField.read w s a n = some r) :
    (r.values.map gold).map baseValue = List.ofFn (HayateCoins.vector n tape) := by
  obtain ⟨len,_,words⟩ := HayateReply.words _ _ _ _ safe count read
  apply List.ext_getElem
  · simp only [List.length_map,List.length_ofFn,len]
  intro j hj hj'
  have lt : j < n := by simpa using hj'
  rw [List.getElem_map,List.getElem_map,List.getElem_ofFn,baseValue]
  have word := words ⟨j,lt⟩
  change ((BitVec.ofNat 64 _).toNat : F) = _
  rw [← word,ZMod.natCast_zmod_val]
open HayatePackedMessages (Offset first round lanes)
open HayatePayload (atSlot ordinal)
open HayateHadamard (shape)

abbrev firstTag := "packed zero first message"
abbrev roundTag := "packed round"

def offset (s : Transcript) : Offset :=
  ⟨(HayateRustFrames.values firstTag s).length,(HayateRustFrames.values roundTag s).length⟩

def line (xs : List Raw) : Input := ordinal xs.length ++ xs.flatMap raw

def matrix (xs : List (List Raw)) : Input := ordinal xs.length ++ xs.flatMap line

theorem line_bytes (v : Fin 46 → Raw) :
    line (List.ofFn v) = round.encode v := by
  rfl

theorem matrix_bytes (v : Fin 8 → Fin 31 → Raw) :
    matrix (List.ofFn fun j => List.ofFn (v j)) = first.encode v := by
  rfl

variable {d : ℕ}

structure Packet (n : ℕ) where
  head : Fin 8 → Fin 31 → Raw
  tail : Fin n → Fin 46 → Raw

def Packet.proof (q : Packet n) (d : ℕ) (limit : n ≤ 68) :
    HayateZero.Proof (shape d) n :=
  ⟨show 2 ≤ 7 by decide,limit,lanes q.head,fun j => HayatePackedMessages.values (q.tail j)⟩

def sent (r : Fin 46 → Raw) : Note := publish roundTag (round.encode r)

def Packet.notes (q : Packet n) :=
  none :: publish firstTag (first.encode q.head) :: List.ofFn (sent ∘ q.tail)

theorem series (f : Fin n → Fin 46 → Raw) (i : ℕ) :
    printed roundTag ((List.ofFn (sent ∘ f)).take i) =
      (List.ofFn (round.encode ∘ f)).take i ∧
    printed firstTag ((List.ofFn (sent ∘ f)).take i) = [] := by
  induction n generalizing i with
  | zero => simp [printed]
  | succ n ih =>
    cases i with
    | zero => simp [printed]
    | succ i =>
      have tail := ih (Fin.tail f) i
      rw [List.ofFn_succ,List.ofFn_succ (f := round.encode ∘ f)]
      simp only [List.take_succ_cons,printed,List.filterMap_cons,sent,publish,
        Function.comp_apply,select,ite_true,
        ite_eq_right (show utf8 roundTag ≠ utf8 firstTag by decide +kernel)]
      exact ⟨congrArg (List.cons _) tail.1,tail.2⟩
theorem printed_prefix (q : Packet n) (i : ℕ) :
    printed firstTag (q.notes.take (i+2)) = [first.encode q.head] ∧
    printed roundTag (q.notes.take (i+2)) = (List.ofFn (round.encode ∘ q.tail)).take i := by
  obtain ⟨r,f⟩ := series q.tail i
  simp only [Packet.notes,List.take_succ_cons,printed,List.filterMap_cons,publish,
    select,ite_true,ite_eq_right (show utf8 firstTag ≠ utf8 roundTag by decide +kernel)]
  exact ⟨congrArg (List.cons _) f,r⟩

theorem visible {q : Packet n} {z : Page}
    (limit : n ≤ 68) (shown : Visible s q.notes i z) :
    HayatePackedMessages.Posted (parent z) (offset s) (q.proof d limit) i := by
  constructor
  · intro ready
    refine ⟨q.head,?_,rfl⟩
    have tag := shown firstTag (.inl rfl)
    rw [show i+1 = (i-1)+2 by omega,(printed_prefix q _).1] at tag
    rw [atSlot,tag,List.getElem?_append_right (by exact le_rfl)]
    simp [offset]
  intro j ready
  refine ⟨q.tail j,?_,rfl⟩
  have tag := shown roundTag (.inr rfl)
  rw [show i+1 = (i-1)+2 by omega,(printed_prefix q _).2] at tag
  rw [atSlot,tag,List.getElem?_append_right (by unfold offset;dsimp;omega)]
  simp only [offset,Nat.add_sub_cancel_left,List.getElem?_take_of_lt (by omega : j.val < i-1)]
  rw [List.getElem?_eq_getElem (by simp),List.getElem_ofFn]
  rfl

theorem Record.advance {q : Packet n} (h : Record cache s t q.notes xs) :
    offset t = (offset s).shift n 1 := by
  have prefixEq := printed_prefix q n
  rw [List.take_of_length_le (by simp [Packet.notes])] at prefixEq
  rw [List.take_of_length_le (by rw [List.length_ofFn])] at prefixEq
  unfold offset Offset.shift
  simp only [h.changes firstTag (.inl rfl),h.changes roundTag (.inr rfl),
    prefixEq.1,prefixEq.2,List.length_append,List.length_cons,List.length_nil,
    List.length_ofFn,Nat.mul_one]
end
end FormalProof4FHE.HasteBoots.HayateRustPrime
