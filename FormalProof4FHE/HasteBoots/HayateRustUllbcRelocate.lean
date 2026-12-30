module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcRawImage

@[expose] public section
/-!
# Relocate addresses in nested Rust values when entering a private call
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcRelocate

open HayateRustUllbcHeap (Datum Heap Root Address)
open HayateRustUllbc (Field)
open HayateRustUllbcFrame (Image)
open HayateRustUllbcRawImage (loadFrame)
open HayateRustSource (sourceBody)
open HayateRustUllbcStore (store replace rebuild)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {r q : Root} {a : Address} {v w : Datum} {values : List Datum}
    {m n i j k : Nat} {before mem after : Heap} {form : Field}
def address (f : Root → Root) : Address → Address
  | .root base => .root (f base)
  | .staticText s => .staticText s
  | .field a form k => .field (address f a) form k
  | .element a k => .element (address f a) k
  | .metadata a => .metadata (address f a)
  | .slice a n => .slice (address f a) n

mutual
def value (f : Root → Root) : Datum → Datum
  | .vacant => .vacant
  | .bits n => .bits n
  | .function fn => .function fn
  | .tuple xs => .tuple (mapValues f xs)
  | .data d tag xs => .data d tag (mapValues f xs)
  | .array xs => .array (mapValues f xs)
  | .vector xs => .vector (mapValues f xs)
  | .pointer a len => .pointer (address f a) len

def mapValues (f : Root → Root) : List Datum → List Datum
  | [] => []
  | x :: xs => value f x :: mapValues f xs
end

@[simp] theorem map_eq (f : Root → Root) (xs : List Datum) :
    mapValues f xs = xs.map (value f) := by
  induction xs <;> simp_all only [mapValues,List.map_nil,List.map_cons]

example (f : Root → Root) : value f (.array [.tuple [.bits 5]]) = .array [.tuple [.bits 5]] := rfl

/-- Caller slots and allocations occupy disjoint parts of the
    callee's allocation space. Static declarations keep their IDs. -/
def push : Root → Root
  | .localSlot d => .allocation (2*d)
  | .allocation d => .allocation (2*d+1)
  | .global g => .global g

/-- A callee-local reference must be rejected before returning. -/
def pop : Root → Root
  | .localSlot d => .localSlot d
  | .allocation d => if d % 2 = 0 then .localSlot (d/2) else .allocation (d/2)
  | .global g => .global g

def outer : Root → Bool
  | .localSlot _ => false
  | _ => true

@[simp] theorem pop_push (r : Root) : pop (push r) = r := by
  cases r <;> simp only [pop,push] <;> split <;> first | congr 1; omega | omega

@[simp] theorem outer_push (r : Root) : outer (push r) = true := by cases r <;> rfl

theorem push_pop (ok : outer r = true) : push (pop r) = r := by
  cases r with
  | localSlot => contradiction
  | global => rfl
  | allocation d =>
    rw [pop]
    split <;> rw [push] <;> congr 1 <;> omega

theorem injective (h : push r = push q) : r = q := by
  simpa only [pop_push] using congrArg pop h

theorem addr_inverse (f g : Root → Root) (left : ∀ r, g (f r) = r) (a : Address) :
    address g (address f a) = a := by
  induction a <;> simp_all only [address]

theorem same_list {α : Type} (f : α → α) (xs : List α) (same : ∀ x ∈ xs, f x = x) :
    xs.map f = xs := by
  simpa only [List.map_id_fun,id_eq] using (List.map_congr_left (f := f) (g := id) (l := xs) same)

theorem value_inverse (f g : Root → Root) (left : ∀ r, g (f r) = r) (v : Datum) :
    value g (value f v) = v := by
  cases v with
  | pointer => simp only [value,addr_inverse f g left]
  | tuple xs | data _ _ xs | array xs | vector xs =>
    have h := same_list (value g ∘ value f) xs (fun x _ => value_inverse f g left x)
    simp only [value,map_eq,List.map_map,h]
  | _ => simp only [value]
termination_by sizeOf v

@[simp] theorem back (v : Datum) : value pop (value push v) = v :=
  value_inverse push pop pop_push v
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcRelocate
