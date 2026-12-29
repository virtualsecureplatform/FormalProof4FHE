module
public import FormalProof4FHE.HasteBoots.HayateMessageBytes

@[expose] public section
/-!
# Reading messages on the parent or active child

Only explicit append frames with the selected label contribute.
The numbering is zero based. A decoder must consume the complete
payload, including any public indices or discriminants.
-/
namespace FormalProof4FHE.HasteBoots.HayatePayload

open InputIndexedOracle (Input Byte)
open NativeTranscript (utf8)
open TranscriptFrame (Frame decodeAll)
open NativePrefixCodec (Codec usize fixed product readCount)
open NativeUsizeMessage (Usize)
open NativeExactCodec (read)
open WhirMultiProof (Raw raw array baseValue)
open WhirProofBytes (word)
open HayateLeaves (Sextic decode)
open HayateGoldSix (K basis)
open HayateProfiles (Tape)
open HayateHistory (Page)
open scoped Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 20000

open HayateMessageBytes (tuple extension)
variable {A B : Type} {n : ℕ}

abbrev Stream := List Frame

def parent (z : Page) : Stream := (decodeAll z.parent).getD []
def child (z : Page) : Stream := (z.active.bind decodeAll).getD []

def fields (label : String) (xs : Stream) :=
  xs.filterMap fun f =>
    if f.kind = 1 ∧ f.label = utf8 label then some f.message else none

def message (label : String) (data : Input) : Frame := ⟨1,utf8 label,data⟩

def atSlot (xs : Stream) (label : String) (i : ℕ) := (fields label xs)[i]?

theorem occurrence (xs ys : Stream) (label : String) (data : Input) :
    atSlot (xs ++ message label data :: ys) label (fields label xs).length = some data := by
  unfold atSlot fields
  rw [List.filterMap_append,List.getElem?_append_right (le_refl _),Nat.sub_self]
  simp [message]

theorem present {xs : Stream} {label : String} {i : ℕ} {data : Input}
    (h : atSlot xs label i = some data) :
    ∃ left right, xs = left ++ message label data :: right ∧ (fields label left).length = i := by
  induction xs generalizing i with
  | nil => simp [atSlot,fields] at h
  | cons f xs ih =>
    by_cases test : f.kind = 1 ∧ f.label = utf8 label
    · have e : f = message label f.message := by
        cases f
        simp only [message,Frame.mk.injEq]
        exact ⟨test.1,test.2,trivial⟩
      cases i with
      | zero =>
        have same : f.message = data := by simpa [atSlot,fields,test] using h
        exact ⟨[],xs,by simpa only [same,List.nil_append] using congrArg (· :: xs) e,rfl⟩
      | succ i =>
        obtain ⟨a,b,ha,hb⟩ := ih (i := i) (by simpa [atSlot,fields,test] using h)
        refine ⟨f::a,b,by rw [ha,List.cons_append],?_⟩
        simp only [fields,List.filterMap_cons,ite_eq_left test,List.length_cons] at hb ⊢
        exact congrArg Nat.succ hb
    obtain ⟨a,b,ha,hb⟩ := ih (i := i) (by simpa [atSlot,fields,test] using h)
    refine ⟨f::a,b,by rw [ha,List.cons_append],?_⟩
    simpa only [fields,List.filterMap_cons,ite_eq_right test] using hb

abbrev prefixed := @HayateFixedBytes.prefixed A

def ordinal (i : ℕ) : Input := usize.encode ⟨i % 2^64,Nat.mod_lt _ (by decide)⟩

theorem small {i : ℕ} (lt : i < 251) : ordinal i = [⟨i,by omega⟩] := by
  have eq : (⟨i % 2^64,Nat.mod_lt _ (by decide)⟩ : Usize) = ⟨i,by omega⟩ :=
    Fin.ext (Nat.mod_eq_of_lt (by omega))
  rw [ordinal,eq]
  exact dite_eq_left lt

def get (xs : Stream) (name : String) (i : ℕ) (c : Codec A) (convert : A → B) :=
  ((atSlot xs name i).bind (read c)).map convert

theorem found (xs : Stream) (name : String) (i : ℕ) (c : Codec A) (convert : A → B)
    (b : B) :
    get xs name i c convert = some b ↔
      ∃ a, atSlot xs name i = some (c.encode a) ∧ convert a = b := by
  unfold get
  simp only [Option.map_eq_some_iff,Option.bind_eq_some_iff,NativeExactCodec.read_iff]
  simp

def collect (g : Fin n → Option A) : Option (Fin n → A) :=
  if h : ∀ i, (g i).isSome then some (fun i => (g i).get (h i)) else none

theorem collected (g : Fin n → Option A) (v : Fin n → A) :
    collect g = some v ↔ ∀ i, g i = some (v i) := by
  constructor
  · unfold collect
    split
    · intro h
      rw [← Option.some.inj h]
      exact fun i => (Option.some_get _).symm
    simp
  intro h
  rw [collect,dite_eq_left (show ∀ i, (g i).isSome by simp [h])]
  exact congrArg some (funext (fun i => Option.some.inj ((Option.some_get _).trans (h i))))

end FormalProof4FHE.HasteBoots.HayatePayload
