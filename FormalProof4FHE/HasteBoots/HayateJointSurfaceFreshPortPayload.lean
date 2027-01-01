module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshPortCells

@[expose] public section
/-! Recover every payload cell from the decoded arguments and read canonical verifier requests back. -/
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

def PortCells.decode (pf : FieldCodec α) (cells : PortCells) : Option (PortData α) := do
  let roots ← rootCell.sequence.get (.vector cells.roots)
  let stages ← claimCell.sequence.get (.vector cells.stages)
  let layouts ← readLayouts cells.layouts
  let proof ← pf.get cells.proof
  return ⟨roots,stages,layouts,proof⟩

def PortData.encode (pf : FieldCodec α) (data : PortData α) : PortCells :=
  ⟨putFields rootCell data.roots,putFields claimCell data.stages,
    putLayouts data.layouts,pf.put data.proof⟩

def portReader (pf : FieldCodec α) : PortReader α :=
  fun mem args => (portCells mem args).bind (PortCells.decode pf)

theorem PortCells.restore {cells : PortCells}
    (read : cells.decode pf = some data) :
    data.encode pf = cells ∧ pf.get cells.proof = some data.proof := by
  obtain ⟨r,rs,rest⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨s,ss,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨l,ls,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨x,px,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  refine ⟨?_,px⟩
  simp only [PortData.encode,fields_exact rs,fields_exact ss,layouts_exact ls,pf.restore px]

theorem port_read_exact (read : portReader pf mem args = some data) :
    portCells mem args = some (data.encode pf) ∧ pf.Valid data.proof := by
  obtain ⟨cs,got,h⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨eq,pv⟩ := PortCells.restore h
  rw [eq,got]
  subst cs
  exact ⟨rfl,pv⟩

theorem PortCells.canonical (ds : List Digest) (u : Source p) (q : NativeBatch.Input p)
    (ok : pf.Valid val₀) :
    let data : PortData α := ⟨Values.roots ds,Values.stages u,Values.layouts q,val₀⟩
    (data.encode pf).decode pf = some data := by
  have roots := roots_valid (α := α) ds
  have stages := claims_valid (α := α) u
  have layouts := layouts_valid (α := α) q
  unfold FieldCodec.Valid at roots stages ok
  change rootCell.sequence.get (.vector (putFields rootCell (Values.roots (α := α) ds))) =
    some (Values.roots (α := α) ds) at roots
  change claimCell.sequence.get (.vector (putFields claimCell (Values.stages (α := α) u))) =
    some (Values.stages (α := α) u) at stages
  simp only [PortData.encode, PortCells.decode,roots,stages,layouts,ok,Option.bind_eq_bind,
    Option.bind_some]
  rfl

variable {obj : HayateDesign.Setup → Bool → Value α} {a : HayateDesign.Setup}
    {w : InputIndexedOracle.World} {reg : ArgumentsAt α} {b : Bool}
    {v : HayateLocations.Version} {k : Nat} {op : Opening n}

theorem fields_of_opening (opened : reg.Opens obj a w b v k op) :
    PortData.fields reg = ⟨Values.points op.request.plan,
      Values.stages (op.request.stages.source op.proof),Values.layouts op.request.stages,
      Values.opening op.proof⟩ := by
  obtain ⟨c,eq,ops⟩ := opened.operands
  unfold PortData.fields
  rw [PortData.mk.injEq]
  exact ⟨
    ((congrArg ArgumentsAt.roots eq).symm.trans ops.args.roots),
    ((congrArg ArgumentsAt.stages eq).symm.trans ops.args.stages),
    ((congrArg ArgumentsAt.layouts eq).symm.trans ops.args.layouts),
    ((congrArg ArgumentsAt.proof eq).symm.trans ops.args.proof)⟩

theorem read_opening_iff (opened : reg.Opens obj a w b v k op) :
    portReader pf mem args = some (PortData.fields reg) ↔
      portCells mem args = some ((PortData.fields reg).encode pf) ∧ pf.Valid reg.proof := by
  refine ⟨port_read_exact,?_⟩
  rintro ⟨cells,valid⟩
  change pf.Valid (PortData.fields reg).proof at valid
  rw [portReader,cells,Option.bind_some,fields_of_opening opened]
  rw [fields_of_opening opened] at valid
  exact PortCells.canonical _ _ _ valid

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
