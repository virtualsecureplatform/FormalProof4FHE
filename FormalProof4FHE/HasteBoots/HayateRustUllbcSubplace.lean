module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcWriteIdentity

@[expose] public section
/-!
# Compare ancestors of writable fields and array elements
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcSubplace

open HayateRustUllbcHeap (Heap Datum Root Address)
open HayateRustUllbc (Field)
open HayateRustUllbcStore (store load_store replace root_eq away rebuild data_fields
  present_rebuild)
open HayateRustUllbcBranchReads (present)
open HayateRustUllbcWriteIdentity (unchanged original)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {a b c d : Address} {r s : Root} {v w obj : Datum} {xs : List Datum}
    {mem post initial final : Heap} {i j k : Nat} {f g : Field}
inductive Child : Address → Address → Prop
  | field (a : Address) (f : Field) (k : Nat) : Child a (.field a f k)
  | element (a : Address) (k : Nat) : Child a (.element a k)

inductive Usable : Address → Prop
  | root (r : Root) : Usable (.root r)
  | next {a b : Address} (base : Usable a) (step : Child a b) : Usable b

inductive Below (a : Address) : Address → Prop
  | here : Below a a
  | next {b c : Address} (base : Below a b) (step : Child b c) : Below a c

def Separate (a b : Address) :=
  ∀ {mem post v}, store mem a v = some post → b.load post = b.load mem

theorem Child.parent_store (step : Child a b) (wrote : store mem b v = some post) :
    ∃ w, store mem a w = some post := by
  cases step with
  | field =>
    rw [store] at wrote
    obtain ⟨obj,_,exec⟩ := Option.bind_eq_some_iff.mp wrote
    obtain ⟨xs,_,next⟩ := Option.bind_eq_some_iff.mp exec
    split at next <;> first | contradiction | exact ⟨_,next⟩
  | element =>
    rw [store] at wrote
    obtain ⟨obj,_,exec⟩ := Option.bind_eq_some_iff.mp wrote
    cases obj <;> try contradiction
    all_goals
      simp only at exec
      split at exec <;> first | contradiction | exact ⟨_,exec⟩

theorem Usable.written (wrote : store mem a v = some post) : Usable a := by
  induction a generalizing v with
  | root => exact .root _
  | field base f k ih =>
    obtain ⟨_,ok⟩ := (Child.field base f k).parent_store wrote
    exact .next (ih ok) (.field ..)
  | element base k ih =>
    obtain ⟨_,ok⟩ := (Child.element base k).parent_store wrote
    exact .next (ih ok) (.element ..)
  | metadata | staticText | slice => contradiction

theorem Child.loads (h : Child a b) (eq : a.load mem = a.load post) :
    b.load mem = b.load post := by
  cases h <;> rw [Address.load,Address.load,eq]

theorem Below.loads (h : Below a b) (eq : a.load mem = a.load post) :
    b.load mem = b.load post := by
  induction h with
  | here => exact eq
  | next _ step ih => exact step.loads ih

theorem Below.first (h : Below a b) : a = b ∨ ∃ c, Child a c ∧ Below c b := by
  induction h with
  | here => exact .inl rfl
  | next _ step ih =>
    rcases ih with rfl | ⟨c,e,sub⟩
    · exact .inr ⟨_,step,.here⟩
    · exact .inr ⟨c,e,.next sub step⟩

theorem Separate.left (h : Separate a b) (step : Child a c) : Separate c b := by
  intro _ _ _ wrote
  obtain ⟨_,ok⟩ := step.parent_store wrote
  exact h ok

theorem Separate.right (h : Separate a b) (sub : Below b c) : Separate a c :=
  fun wrote => sub.loads (h wrote)

theorem distinct (h : r ≠ s) : Separate (.root r) (.root s) := by
  intro mem post v wrote
  cases r <;> try contradiction
  all_goals
    cases wrote
    rw [Address.load,Address.load,away (Ne.symm h)]
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcSubplace
