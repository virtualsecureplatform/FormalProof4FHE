module
public import FormalProof4FHE.HasteBoots.HayateRustRepresentation
public import FormalProof4FHE.HasteBoots.HayateRustUllbcHeap

@[expose] public section
/-!
# Lossless storage of typed proof fields in raw Rust memory
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcWriter

open HayateRustRepresentation (Carrier Encoding Encoder)
open HayateRustCalls (Value)
open HayateRustUllbcHeap (Datum)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {α X Y : Type} {c : Carrier} {e : Encoding α c} {k : Encoder α X}
/-- Write a protocol value to a Rust datum. Equality of the stored
    values implies equality of the original typed objects. -/
structure Writer (k : Encoder α X) where
  put : Value α → Datum
  unique : ∀ x y, put (k.emit x) = put (k.emit y) → x = y

def Writer.value (p : Writer k) (x : X) := p.put (k.emit x)

theorem Writer.same (p : Writer k) (x y : X) : p.value x = p.value y ↔ x = y :=
  ⟨p.unique x y,congrArg p.value⟩

def record (decl : Nat) (fields : List (Value α → Datum)) : Value α → Datum
  | .fields xs =>
    if xs.length = fields.length then
      .data decl none (List.zipWith (fun f x => f x) fields xs)
    else .vacant
  | _ => .vacant
def phantom (decl : Nat) : Writer (HayateRustRepresentation.unit (α := α)) where
  put _ := .data decl none []
  unique := fun _ _ _ => Subsingleton.elim _ _

def empty : Writer (HayateRustRepresentation.unit (α := α)) where
  put _ := .tuple []
  unique := fun _ _ _ => Subsingleton.elim _ _

def inner (p : Writer k) : Writer (HayateRustRepresentation.wrapped k) where
  put v := p.put (v.get 0)
  unique x y h := p.unique x y h

def option (decl : Nat) (p : Writer k) : Writer (HayateRustRepresentation.optional k) where
  put
    | .variant 0 [] => .data decl (some 0) []
    | .variant 1 [v] => .data decl (some 1) [p.put v]
    | _ => .vacant
  unique := by
    intro x y h
    cases x <;> cases y
    · rfl
    · cases (Datum.data.inj h).2.1
    · cases (Datum.data.inj h).2.1
    · exact congrArg some (p.unique _ _ (List.cons.inj (Datum.data.inj h).2.2).1)
def members (put : Value α → Datum) : Value α → List Datum
  | .fields xs => xs.map put
  | _ => []

theorem mapped (p : Writer k) {xs ys : List X}
    (h : xs.map p.value = ys.map p.value) : xs = ys :=
  by
    induction xs generalizing ys with
    | nil => cases ys <;> first | rfl | cases h
    | cons x xs ih =>
      cases ys with
      | nil => cases h
      | cons y ys =>
        obtain ⟨eq,rest⟩ := List.cons.inj h
        rw [(p.same x y).mp eq,ih rest]

def vector (items : Y → List X) (unique : ∀ {u v}, items u = items v → u = v) (p : Writer k) :
    Writer (HayateRustRepresentation.sequence items unique k) where
  put v := .vector (members p.put v)
  unique := by
    intro x y h
    have eq : ((items x).map k.emit).map p.put = ((items y).map k.emit).map p.put :=
      Datum.vector.inj h
    rw [List.map_map,List.map_map] at eq
    exact unique (mapped p eq)

def fixed (items : Y → List X) (unique : ∀ {u v}, items u = items v → u = v) (p : Writer k) :
    Writer (HayateRustRepresentation.sequence items unique k) where
  put v := .array (members p.put v)
  unique := by
    intro x y h
    have eq : ((items x).map k.emit).map p.put = ((items y).map k.emit).map p.put :=
      Datum.array.inj h
    rw [List.map_map,List.map_map] at eq
    exact unique (mapped p eq)
/-- Primitive and container writers for a particular Rust carrier.
    The generated compositions fix the order of the record fields,
    declaration numbers and variant tags. -/
structure Fields (e : Encoding α c) where
  gold : Writer e.gold
  extension : Writer e.extension
  digest : Writer e.digest
  uint32 : Writer e.uint32
  uint64 : Writer e.uint64
  vec : {X : Type} → {k : Encoder α X} → Writer k → Writer (e.vec k)
  array2 : {X : Type} → {k : Encoder α X} → Writer k → Writer (e.array2 k)
  ciphertext : Writer e.ciphertext
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcWriter
