module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcSynchronize

@[expose] public section
/-!
# Track agreement with a returning Rust heap across overlapping slice writes
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcSlicePatch

open HayateRustUllbcHeap (Heap Datum Root Address)
open HayateRustUllbc (Field)
open HayateRustUllbcStore (store load_store replace root_eq away rebuild data_fields
  present_rebuild)
open HayateRustUllbcBranchReads (present)
open HayateRustUllbcWriteIdentity (original)
open HayateRustUllbcSiblings (other_form)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {a b : Address} {r : Root} {x y z v w : Datum} {xs ys zs : List Datum}
    {mem post final : Heap} {i j k n : Nat} {f g : Field} {u t q : Option Datum}
def slot (xs : List Datum) (k : Nat) := xs[k]?.bind Datum.present

/-- A change copies the final value, leaves the location untouched, or
    edits children independently. A slice write may edit several children
    and preserves the backing container and its length. -/
inductive Patch : Option Datum → Option Datum → Option Datum → Prop
  | keep (old target) : Patch old old target
  | copy (old target) : Patch old target target
  | fields {x y z : Datum} {f : Field} {xs ys zs : List Datum}
      (src : x.fields f = some xs) (dst : y.fields f = some ys)
      (ref : z.fields f = some zs) (len : xs.length = ys.length)
      (parts : ∀ k, Patch (slot xs k) (slot ys k) (slot zs k)) :
      Patch (some x) (some y) (some z)
  | elements {x y z : Datum} {xs ys zs : List Datum}
      (src : x.elements = some xs) (dst : y.elements = some ys)
      (ref : z.elements = some zs) (len : xs.length = ys.length)
      (kind : xs = ys → x = y)
      (parts : ∀ k, Patch (slot xs k) (slot ys k) (slot zs k)) :
      Patch (some x) (some y) (some z)

theorem present_inj (h : x.present = y.present) : x = y := by
  cases x <;> cases y <;> first | contradiction | rfl | exact Option.some.inj h

theorem slots (len : xs.length = ys.length) (atIndex : ∀ i, slot xs i = slot ys i) :
    xs = ys := by
  apply List.ext_getElem len
  intro i hx hy
  have eq := atIndex i
  rw [slot,slot,List.getElem?_eq_getElem hx,List.getElem?_eq_getElem hy] at eq
  exact present_inj eq

theorem Patch.preserves (change : Patch u t q) (same : u = q) : t = q := by
  induction change with
  | keep => exact same
  | copy => rfl
  | @fields x y z f xs ys zs src dst ref len parts ih =>
    cases same
    cases src.symm.trans ref
    have eq : xs = ys := slots len (fun j => (ih j rfl).symm)
    cases eq
    exact congrArg some ((original dst).symm.trans (original src))
  | @elements x y z xs ys zs src dst ref len kind parts ih =>
    cases same
    cases src.symm.trans ref
    exact congrArg some (kind (slots len (fun j => (ih j rfl).symm))).symm
def field (u : Option Datum) (f : Field) (i : Nat) := do
  let xs ← (← u).fields f
  slot xs i

def element (u : Option Datum) (i : Nat) := do
  let xs ← (← u).elements
  slot xs i

def metadata (u : Option Datum) := do
  let n ← (← u).metadata
  return Datum.bits n

def view (u : Option Datum) (n : Nat) := do
  let xs ← (← u).elements
  if n ≤ xs.length then some (Datum.array (xs.take n)) else none

theorem no_fields (h : x.elements = some xs) (f : Field) :
    x.fields f = none := by cases x <;> cases f <;> first | contradiction | rfl

theorem no_elements (h : x.fields f = some xs) :
    x.elements = none := by rw [← original h]; cases f <;> rfl

theorem no_metadata (h : x.elements = some xs) : x.metadata = none := by
  cases x <;> first | contradiction | rfl

theorem Patch.field_at (change : Patch u t q) (g : Field) (k : Nat) :
    Patch (field u g k) (field t g k) (field q g k) := by
  cases change with
  | keep => exact .keep ..
  | copy => exact .copy ..
  | @fields x y z f xs ys zs src dst ref _ parts =>
    by_cases eq : f = g
    · subst g
      simp only [field,Option.bind_eq_bind,Option.bind_some,src,dst,ref]
      exact parts k
    · simp only [field,Option.bind_eq_bind,Option.bind_some,other_form src eq,other_form dst eq]
      exact .keep ..
  | elements src dst =>
    simp only [field,Option.bind_eq_bind,Option.bind_some,no_fields src,no_fields dst]
    exact .keep ..

theorem Patch.element_at (change : Patch u t q) (k : Nat) :
    Patch (element u k) (element t k) (element q k) := by
  cases change with
  | keep => exact .keep ..
  | copy => exact .copy ..
  | fields src dst =>
    simp only [element,Option.bind_eq_bind,Option.bind_some,no_elements src,no_elements dst]
    exact .keep ..
  | elements src dst ref _ _ parts =>
    simp only [element,Option.bind_eq_bind,Option.bind_some,src,dst,ref]
    exact parts k

theorem Patch.meta (change : Patch u t q) :
    Patch (metadata u) (metadata t) (metadata q) := by
  cases change with
  | keep => exact .keep ..
  | copy => exact .copy ..
  | @fields x y z f xs ys zs src dst =>
    rw [← original src,← original dst]
    cases f <;> exact .keep ..
  | elements src dst =>
    simp only [metadata,Option.bind_eq_bind,Option.bind_some,no_metadata src,no_metadata dst]
    exact .keep ..
theorem before (lt : k < n) (xs : List Datum) :
    slot (xs.take n) k = slot xs k := by simp [slot,lt]

theorem beyond (le : n ≤ k) (xs : List Datum) :
    slot (xs.take n) k = none := by simp [slot,List.getElem?_take,Nat.not_lt.mpr le]

theorem Patch.view_at (change : Patch u t q) (seen : view q n = some v) :
    Patch (view u n) (view t n) (view q n) := by
  cases change with
  | keep => exact .keep ..
  | copy => exact .copy ..
  | fields src dst =>
    simp only [view,Option.bind_eq_bind,Option.bind_some,no_elements src,no_elements dst]
    exact .keep ..
  | @elements x y z xs ys zs src dst ref len kind parts =>
    simp only [view,Option.bind_eq_bind,Option.bind_some,src,dst,ref] at seen ⊢
    split at seen
    · rename_i lt
      rw [ite_eq_left lt,← len]
      split
      · refine .elements (xs := xs.take n) (ys := ys.take n) (zs := zs.take n)
          rfl rfl rfl (by simp [len]) (congrArg Datum.array) ?_
        intro k
        by_cases h : k < n
        · rw [before h,before h,before h]
          exact parts k
        · rw [beyond (Nat.le_of_not_lt h),beyond (Nat.le_of_not_lt h)]
          exact .keep ..
      · exact .keep ..
    · contradiction

def Aligned (mem post final : Heap) : Prop :=
  ∀ r, Patch ((mem r).present) ((post r).present) ((final r).present)

theorem Aligned.read (h : Aligned mem post final) (seen : a.load final = some v) :
    Patch (a.load mem) (a.load post) (a.load final) := by
  induction a generalizing v with
  | root r => exact h r
  | staticText => exact .keep ..
  | field b f k ih =>
    rw [Address.load] at seen
    obtain ⟨_,ok,_⟩ := Option.bind_eq_some_iff.mp seen
    exact (ih ok).field_at f k
  | element b k ih =>
    rw [Address.load] at seen
    obtain ⟨_,ok,_⟩ := Option.bind_eq_some_iff.mp seen
    exact (ih ok).element_at k
  | metadata b ih =>
    rw [Address.load] at seen
    obtain ⟨_,ok,_⟩ := Option.bind_eq_some_iff.mp seen
    exact (ih ok).meta
  | slice b n ih =>
    rw [Address.load] at seen
    obtain ⟨_,ok,_⟩ := Option.bind_eq_some_iff.mp seen
    exact (ih ok).view_at seen
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcSlicePatch
