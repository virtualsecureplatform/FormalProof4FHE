module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcRelocate

@[expose] public section
/-!
# Reject return values that would retain a reference to a popped Rust frame
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcEscape

open HayateRustUllbcHeap (Datum Heap Root Address)
open HayateRustUllbc (Field)
open HayateRustUllbcFrame (Image)
open HayateRustUllbcRawImage (loadFrame)
open HayateRustSource (sourceBody)
open HayateRustUllbcStore (store replace rebuild)
open HayateRustUllbcRelocate
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {r q : Root} {a : Address} {v w : Datum} {values : List Datum}
    {m n i j k : Nat} {before mem after : Heap} {form : Field}
def allowed : Address → Bool
  | .root r => outer r
  | .staticText _ => true
  | .field a .. | .element a .. | .metadata a | .slice a _ => allowed a

mutual
def safe : Datum → Bool
  | .pointer a _ => allowed a
  | .tuple xs | .data _ _ xs | .array xs | .vector xs => safeList xs
  | _ => true

def safeList : List Datum → Bool
  | [] => true
  | x :: xs => safe x && safeList xs
end

theorem all_safe (xs : List Datum) : safeList xs = xs.all safe := by
  induction xs <;> simp_all only [safeList,List.all_nil,List.all_cons]

theorem allowed_address (ok : allowed a = true) : address push (address pop a) = a := by
  induction a <;> simp_all only [allowed,address,push_pop]

theorem address_allowed (a : Address) : allowed (address push a) = true := by
  induction a <;> simp_all only [allowed,address,outer_push]

theorem escaped {v : Datum} (ok : safe v = true) : value push (value pop v) = v := by
  cases v with
  | pointer => simp only [safe] at ok; simp only [value,allowed_address ok]
  | tuple xs | data _ _ xs | array xs | vector xs =>
    simp only [safe,all_safe,List.all_eq_true] at ok
    have h := same_list (value push ∘ value pop) xs fun x hx => escaped (ok x hx)
    simp only [value,map_eq,List.map_map,h]
  | _ => rfl
termination_by sizeOf v

theorem safe_input (v : Datum) : safe (value push v) = true := by
  cases v with
  | pointer => exact address_allowed _
  | tuple xs | data _ _ xs | array xs | vector xs =>
    simp only [value,map_eq,safe,all_safe,List.all_eq_true,List.mem_map]
    rintro _ ⟨x,hx,rfl⟩
    exact safe_input x
  | _ => rfl
termination_by sizeOf v

/-- Convert a returned object, or fail if any pointer into the
    disappearing frame remains, even inside a closure or vector. -/
def exportValue (v : Datum) : Option Datum :=
  if safe v then some (value pop v) else none

theorem export_iff : exportValue v = some w ↔ v = value push w := by
  constructor
  · intro h
    rw [exportValue] at h
    split at h
    · rename_i good
      cases h
      exact (escaped good).symm
    · contradiction
  · rintro rfl
    simp only [exportValue,safe_input,ite_true,back]

theorem imported (v : Datum) : exportValue (value push v) = some v :=
  export_iff.mpr rfl

example : exportValue (.data 2 (some 1)
    [.vector [.tuple [.pointer (.field (.root (.localSlot 0)) (.tuple 1) 0) none]]]) = none :=
  rfl
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcEscape
