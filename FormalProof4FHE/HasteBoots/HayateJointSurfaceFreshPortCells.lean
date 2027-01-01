module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshPortClaims

@[expose] public section
/-! Follow shared pointers and slice metadata for the six Rust PCS operands and retain the dereferenced cells. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustCalls (Value)
open HayateRustUllbcHeap (Datum Heap)
open HayateRustUllbcHeap renaming Address → Addr
open NativeRootMessage (Digest)
open WhirProofBytes (Vec)
open NativeUsizeMessage (Usize)
open HayateDeferredStages (Slot tables queries original ntt)
open HayateDeferredLayout (Source)
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 30000

namespace MachineCode.Blocks.Fresh
variable {α β : Type} {n : Nat} {p : HayateReadRows.Plan n} {u : Source p}
    {raw : Datum} {val₀ : Value α} {xs : List Datum} {ys : List (Value α)}
variable {mem : Heap} {args : List Datum} {pf : FieldCodec α} {data : PortData α}

def borrowSlice (mem : Heap) : Datum → Option (List Datum)
  | .pointer p (some n) => do
    let .array xs ← (p.slice n).load mem | none
    some xs
  | _ => none

def borrowOne (mem : Heap) : Datum → Option Datum
  | .pointer p none => p.load mem
  | _ => none

def borrowLayouts (mem : Heap) : Datum → Option (Option (List Datum))
  | .data 353 (some 0) [] => some none
  | .data 353 (some 1) [ref] => some <$> borrowSlice mem ref
  | _ => none

/-- The three slices are stored in order after dereferencing. The proof
is an owned value in its original Rust representation. -/
structure PortCells where
  roots : List Datum
  stages : List Datum
  layouts : Option (List Datum)
  proof : Datum

def portCells (mem : Heap) : List Datum → Option PortCells
  | [_,_,rs,ss,ls,pf] => do
    let refs ← borrowSlice mem rs
    let roots ← refs.mapM (borrowOne mem)
    let stages ← borrowSlice mem ss
    let layouts ← borrowLayouts mem ls
    let proof ← borrowOne mem pf
    return ⟨roots,stages,layouts,proof⟩
  | _ => none

def readLayouts : Option (List Datum) → Option (Value α)
  | none => some (.variant 0 [])
  | some xs => do return .variant 1 [← layoutCell.sequence.get (.vector xs)]

def putLayouts : Value α → Option (List Datum)
  | .variant 1 [.fields rows] => some (rows.map layoutCell.put)
  | _ => none

def putFields (codec : FieldCodec α) (v : Value α) := (Values.elements v).map codec.put

theorem fields_exact {codec : FieldCodec α}
    (read : codec.sequence.get (.vector xs) = some val₀) :
    putFields codec val₀ = xs := by
  obtain ⟨vs,vals,eq⟩ := Option.map_eq_some_iff.mp read
  cases eq
  exact FieldCodec.restore_list vals

theorem layouts_exact {ls : Option (List Datum)} (read : readLayouts ls = some val₀) :
    putLayouts val₀ = ls := by
  cases ls with
  | none => cases read; rfl
  | some xs =>
    obtain ⟨v,got,eq⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨ys,mapped,fields⟩ := Option.map_eq_some_iff.mp got
    cases fields
    cases eq
    exact congrArg some (FieldCodec.restore_list mapped)

theorem layouts_valid (q : NativeBatch.Input p) :
    readLayouts (α := α) (putLayouts (Values.layouts (α := α) q)) = some (Values.layouts q) := by
  unfold Values.layouts
  split
  · have ok := layout_valid (α := α) q
    unfold FieldCodec.Valid at ok
    cases eq : Values.rows (α := α) q with
    | fields xs =>
      rw [eq] at ok
      rw [putLayouts, readLayouts,show layoutCell.sequence.get (.vector (xs.map layoutCell.put)) =
        some (.fields xs) from ok]
      rfl
    | _ => unfold Values.rows at eq; split at eq <;> contradiction
  rfl

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
