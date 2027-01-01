module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshPortPayload

@[expose] public section
/-! Read the root cells, optional layout and third stage index in their Rust representation. -/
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
open HayateDesign (Setup)
open InputIndexedOracle (World)
open HayateLocations (Version)
open Notice.Headers (Session)
open HayateFlow (Cursor)
variable {obj : Setup → Bool → Value α} {a : Setup} {w : World} {reg : ArgumentsAt α}
    {b : Bool} {v : Version} {k : Nat} {op : Opening n} {ds : List Digest} {T : Type}
    {h : Session v k} {left right : ArgumentsAt α} {dest mid : Cursor}

def rootWord (d : Digest) := rootCell.put (Values.item (α := Unit) d)

theorem root_word (d : Digest) : rootCell.put (Values.item (α := α) d) = rootWord d := rfl

theorem root_word_inj : Function.Injective rootWord := by
  intro x y eq
  have one := root_valid (α := Unit) x
  have two := root_valid (α := Unit) y
  change rootCell.get (rootWord x) = some (Values.item (α := Unit) x) at one
  change rootCell.get (rootWord y) = some (Values.item (α := Unit) y) at two
  rw [eq,two] at one
  exact Values.item_injective (Option.some.inj one.symm)

theorem root_words (ds : List Digest) :
    putFields rootCell (Values.roots (α := α) ds) = ds.map rootWord := by
  simp only [putFields,Values.roots,Values.elements,List.map_map,Function.comp_def,root_word]

def leadingTable : Datum → Option Nat
  | .data 171 none [.vector (.bits i :: _),_,_,_] => some i
  | _ => none

def tableAt2 (cs : List Datum) := cs[2]?.bind leadingTable

theorem stage_leading (u : Source p) (i : Slot u) :
    leadingTable (claimCell.put (Values.stage (α := α) u i)) =
      (Values.request (Values.stage (α := α) u i)).tables.head? := by
  rw [Values.requested]
  unfold Values.stage
  cases tables u i <;> rfl

theorem cell_offset (u : Source p) :
    tableAt2 (putFields claimCell (Values.stages (α := α) u)) =
      (Values.registry (Values.stages (α := α) u))[2]?.bind fun s => s.tables.head? := by
  simp only [tableAt2, putFields, Values.registry, Values.stages, Values.elements,
    List.map_ofFn]
  simp only [List.getElem?_ofFn]
  split
  · exact stage_leading u _
  rfl

theorem cell_tag (q : NativeBatch.Input p) :
    (putLayouts (Values.layouts (α := α) q)).isSome.toNat =
      (Values.layouts (α := α) q).tag := by
  unfold Values.layouts Values.rows
  split <;> try rfl
  split <;> rfl

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
