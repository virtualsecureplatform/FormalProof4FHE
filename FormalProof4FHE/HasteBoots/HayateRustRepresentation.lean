module
public import FormalProof4FHE.HasteBoots.HayateRustCalls

@[expose] public section
/-!
# Lossless projection of concrete proof records

The carrier fixes the Rust primitive and container types. The separate
encoding selects how these primitives appear in verifier call frames.
Every constructor preserves distinctions between typed values, including
noncanonical field representatives. This is an in-memory interface.
-/
namespace FormalProof4FHE.HasteBoots.HayateRustRepresentation
open HayateRustCalls

noncomputable section

structure Carrier where
  gold : Type
  extension : Type
  digest : Type
  uint32 : Type
  uint64 : Type
  vec : Type → Type
  array2 : Type → Type

structure Encoder (α V : Type) where
  emit : V → Value α
  unique : ∀ {x y}, emit x = emit y → x = y

variable {α U W : Type}

theorem Encoder.same (e : Encoder α U) (x y : U) : e.emit x = e.emit y ↔ x = y :=
  ⟨e.unique,congrArg e.emit⟩

def unit : Encoder α Unit where
  emit _ := .fields []
  unique := fun {_ _} _ => Subsingleton.elim _ _

/-- Preserve a Rust one-field struct where the caller accesses its
inner field, in particular the profile identifier sent to the transcript. -/
def wrapped (e : Encoder α U) : Encoder α U where
  emit x := .fields [e.emit x]
  unique := by
    intro x y h
    exact e.unique (List.cons.inj (Value.fields.inj h)).1

def optional (e : Encoder α U) : Encoder α (Option U) where
  emit
    | none => .variant 0 []
    | some x => .variant 1 [e.emit x]
  unique := by
    intro x y h
    cases x <;> cases y <;> simp [Encoder.same] at h ⊢
    exact h

theorem map_injective (e : Encoder α U) {x y : List U}
    (h : x.map e.emit = y.map e.emit) : x = y := by
  induction x generalizing y with
  | nil => cases y <;> simp_all
  | cons v vs ih =>
    cases y with
    | nil => cases h
    | cons w ws =>
      obtain ⟨a,b⟩ := List.cons.inj h
      rw [e.unique a,ih b]

def sequence (values : W → List U) (faithful : ∀ {x y}, values x = values y → x = y)
    (e : Encoder α U) : Encoder α W where
  emit xs := .fields ((values xs).map e.emit)
  unique := fun {_ _} h => faithful (map_injective e (Value.fields.inj h))

structure Encoding (α : Type) (c : Carrier) where
  gold : Encoder α c.gold
  extension : Encoder α c.extension
  digest : Encoder α c.digest
  uint32 : Encoder α c.uint32
  uint64 : Encoder α c.uint64
  vec : {X : Type} → Encoder α X → Encoder α (c.vec X)
  array2 : {X : Type} → Encoder α X → Encoder α (c.array2 X)
  ciphertext : Encoder α (c.vec c.gold × c.gold)

end
end FormalProof4FHE.HasteBoots.HayateRustRepresentation
