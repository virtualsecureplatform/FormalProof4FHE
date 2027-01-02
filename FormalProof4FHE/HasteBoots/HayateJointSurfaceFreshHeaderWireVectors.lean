module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshHeaderPayload

@[expose] public section
/-! Serialize Rust vectors at their actual lengths and prove agreement with the bounded array codec. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustUllbcHeap (Datum Heap)
open HayateRustUllbcCall (Request)
open HayateSetupBytes (Roots Switching)
open NativePrefixCodec (Codec)
open NativeRootMessage (Digest)
open HayatePayload (ordinal)
open WhirMultiProof (Raw)
open HayateLocations (Version)
open HayateStatementWords (Cipher Gate Acc Mask Lut)
open Wire (Bytes)
noncomputable section
set_option maxHeartbeats 3800000
set_option maxRecDepth 56000
namespace MachineCode.Blocks.Fresh
variable {α : Type} {n k : Nat} {v : Version} {cell : Datum} {cells : List Datum}
    {xs : List α} {mem : Heap} {out : Bytes}

abbrev HeaderField := Datum → Option Bytes

def headerList (put : α → Datum) (xs : List α) := Datum.vector (xs.map put)

def headerArray (put : α → Datum) (xs : Fin n → α) := headerList put (List.ofFn xs)

def wireItems (read : HeaderField) (xs : List Datum) : Option Bytes := do
  let chunks ← xs.mapM read
  return ordinal xs.length ++ chunks.flatten

def wireVec (read : HeaderField) : HeaderField
  | .vector xs | .array xs => wireItems read xs
  | _ => none

def EncodesField (read : HeaderField) (put : α → Datum) (c : Codec α) :=
  ∀ x, read (put x) = some (c.encode x)

theorem wire_map {read : HeaderField} {put : α → Datum} {c : Codec α}
    (round : EncodesField read put c) (xs : List α) :
    (xs.map put).mapM read = some (xs.map c.encode) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,List.mapM_cons,round x,Option.bind_eq_bind,Option.bind_some,ih]
    rfl

theorem wire_list {read : HeaderField} {put : α → Datum} {c : Codec α}
    (round : EncodesField read put c) (xs : List α) :
    wireVec read (headerList put xs) = some (ordinal xs.length ++ xs.flatMap c.encode) := by
  rw [headerList,wireVec,wireItems,wire_map round,Option.bind_eq_bind,Option.bind_some]
  simp only [List.length_map,List.flatMap_def]
  rfl

theorem wire_array {read : HeaderField} {put : α → Datum} {c : Codec α}
    (round : EncodesField read put c) (fit : n < 2^64) :
    EncodesField (wireVec read) (headerArray (n := n) put) (NativePrefixCodec.fixed c n fit) := by
  intro xs
  rw [headerArray,wire_list round]
  have size : (List.ofFn xs).length < 2^64 := by simpa only [List.length_ofFn] using fit
  have eq : (⟨(List.ofFn xs).length % 2^64,Nat.mod_lt _ (by decide)⟩ : Fin (2^64)) =
      ⟨(List.ofFn xs).length,size⟩ := Fin.ext (Nat.mod_eq_of_lt size)
  rw [ordinal,eq]
  rfl


end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
