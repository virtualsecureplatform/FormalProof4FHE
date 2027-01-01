module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshPortColumns

@[expose] public section
/-! Characterize all remaining register comparisons by cells at the two PCS calls. -/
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

theorem encoded_roots_iff (reply : PortReply T obj a w reg dest) :
    ((PortData.fields reg).encode pf).roots = ds.map rootWord ↔ reg.roots = Values.roots ds := by
  obtain ⟨n,b,v,k,f,op,rfl,_,verified,_⟩ := reply
  change putFields rootCell (f.pcs.arg 2) = _ ↔ f.pcs.arg 2 = _
  rw [verified.operand.args.roots,Values.points,root_words,Values.roots_injective.eq_iff,
    (List.map_injective_iff.mpr root_word_inj).eq_iff]

theorem encoded_tag (reply : PortReply T obj a w reg dest) :
    ((PortData.fields reg).encode pf).layouts.isSome.toNat = reg.layouts.tag := by
  obtain ⟨n,b,v,k,f,op,rfl,_,verified,_⟩ := reply
  change (putLayouts (f.pcs.arg 4)).isSome.toNat = (f.pcs.arg 4).tag
  rw [verified.operand.args.layouts,cell_tag]

theorem encoded_offset (reply : PortReply T obj a w reg dest) :
    tableAt2 ((PortData.fields reg).encode pf).stages = reg.keyTable := by
  obtain ⟨n,b,v,k,f,op,rfl,_,verified,_⟩ := reply
  unfold ArgumentsAt.keyTable
  simp only [PortData.encode, PortData.fields, argumentsAt,verified.operand.args.stages,cell_offset]

structure CellChecks (h : Session v k) (x y : PortCells) : Prop where
  main : x.roots = (Roster.order h true).map rootWord
  key : y.roots = (Roster.order h false).map rootWord
  overlap : v = .prefixed → k = 19 → x.layouts.isSome.toNat = 1
  offset : k = 1 → tableAt2 y.stages = some (if v = .fused then 14 else 26)

theorem cells_iff (first : PortReply T obj a w left mid)
    (second : PortReply T obj a w right dest) :
    CellChecks h ((PortData.fields left).encode pf) ((PortData.fields right).encode pf) ↔
      RootChecks h left right := by
  constructor
  · intro c
    exact ⟨(encoded_roots_iff first).mp c.main,(encoded_roots_iff second).mp c.key,
      fun v k => (encoded_tag first).symm.trans (c.overlap v k),
      fun k => (encoded_offset second).symm.trans (c.offset k)⟩
  · intro c
    exact ⟨(encoded_roots_iff first).mpr c.main,(encoded_roots_iff second).mpr c.key,
      fun v k => (encoded_tag first).trans (c.overlap v k),
      fun k => (encoded_offset second).trans (c.offset k)⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
