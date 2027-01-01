module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLimitOrdinalSize

@[expose] public section
/-! A shared length-preservation check for ordinal_sources and stacked_oracles. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustCalls (Call)
open HayateRustUllbcHeap (Datum Heap Root)
open HayateRustUllbcHeap renaming Address → Addr
open HayateRustUllbcCall (Reply Request)
open HayateRustUllbcRelocate (push value)
open HayateRustUllbcRelocate renaming address → migrate
open HayateRustUllbcStore (replace away root_eq)
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 44000
namespace MachineCode.Blocks.Fresh
open Parents (Locals carries keeps Sends Nested Before)
open Loop (overwrite Incoming uniqueFrom)
open Loop.Wiring.Prelude (Walk Transition)
variable {α S : Type} {i j k n d r size tx ℓ : Nat}
    {lib : Imports S} {pick : Decode α S} {entry : Input α S}
    {origin mem post after taken middle : Heap} {xs rows slots : List Datum}
    {a₀ : Addr} {cell : Datum}
variable {src dst fn u v h t off : Nat}
open Parents (apart reborrow)

def SmallVector (d : Nat) (mem : Heap) :=
  ∃ rs, mem (.localSlot d) = .vector rs ∧ rs.length ≤ 32

/-- Neither the inputs nor the output have an imposed maximum here.
Each source adapter produces one element per second-argument index. -/
def mapsSources (args : List Datum) (out : Datum) :=
  match args[1]?, out with
  | some (.pointer _ (some n)), .vector rs => rs.length == n
  | _, _ => false

def SizeMap (lib : Imports S) (i j : Nat) :=
  ∀ x m q ans y, lib.foreign i j x m q = some (ans,y) →
    mapsSources q.values ans.value = true

theorem SizeMap.short (ok : SizeMap lib i j)
    (tr : Transition lib i j mem after) (initial : SliceCount src mem)
    (pc : Loop.producer i j = some (dst,fn))
    (arg : carries i j 1 d = true)
    (safe : apart i j 0 1 src d = true)
    (copy : (source i j).map (fun b => b.body.take 1) = some [reborrow src d u v h t]) :
    SmallVector dst after := by
  obtain ⟨a,n,cell,le⟩ := initial
  obtain ⟨p,_,_,valid,here,rfl,rfl⟩ := tr
  obtain ⟨ev,hit,_,sent,_,result⟩ := Loop.produced pc valid here
  obtain ⟨m,prepared⟩ := prepared_at valid here hit
  have slice := prepared.ops.slice cell safe copy
  have read := (prepared.moved 1 d arg).trans (congrArg some slice)
  have checked := ok _ _ _ _ _ sent
  unfold mapsSources at checked
  rw [read] at checked
  cases eq : ev.answer.value <;> rw [eq] at checked <;> try contradiction
  exact ⟨_,result.trans eq,(beq_iff_eq.mp checked).le.trans le⟩

theorem SmallVector.view (small : SmallVector src mem)
    (tr : Transition lib i j mem after) (reader : ReadOnlyAt lib i j derefVec)
    (pc : Loop.producer i j = some (dst,fn))
    (arg : carries i j 0 d = true) (kept : keeps [src] i j = true) (diff : dst ≠ src)
    (safe : apart i j off 2 src d = true)
    (ref : ∀ m : Heap, Parents.readPart i j off 2 d m = some (Parents.localPointer src)) :
    SliceCount dst after := by
  obtain ⟨rows,stored,le⟩ := small
  obtain ⟨mid,ev,step⟩ := pure_step tr reader pc
  obtain ⟨rs,held,ptr⟩ := step.columns (step.ops.extract stored safe (fun m _ => ref m))
    arg kept diff
  rw [stored] at held
  cases held
  exact ⟨_,_,ptr,le⟩

theorem SliceCount.cross (small : SliceCount src mem)
    (sent : Sends i j k mem after)
    (saved : keeps [] i j = true) (arg : carries i j n d = true)
    (safe : apart i j off 1 src d = true)
    (copy : (source i j).map (fun b => (b.body.drop off).take 1) =
      some [reborrow src d u v h t]) :
    SliceCount (n+1) after := by
  obtain ⟨a,size,ptr,le⟩ := small
  obtain ⟨_,_,_,ops,_,_,args⟩ := sent.unpack saved
  exact ⟨migrate push a,size,(args _ _ arg).trans (congrArg (value push)
    (ops.slice ptr safe copy)),le⟩


end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
