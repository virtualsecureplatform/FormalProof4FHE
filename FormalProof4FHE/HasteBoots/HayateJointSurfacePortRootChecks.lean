module
public import FormalProof4FHE.HasteBoots.HayateJointSurfacePortCounts

@[expose] public section
/-! Recover the two layout discriminants from the committed vectors and the checked row bounds. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 30000
set_option exponentiation.threshold 1024

namespace Caller
open HayateRustCalls (Call Value)
open HayateLocations (Version)
open HayateDesign (Setup)
open InputIndexedOracle (World)
open HayateFlow (Cursor)
open ByteOracle.Xof.Deferred (Request)
open HayateGeometryLayout renaming native → rowLayout
variable {α S T : Type} {b b' : Bool} {v v' : Version} {k k' n n' : ℕ}
    {obj : Setup → Bool → Value α} {a : Setup} {w : World} {c : Call α} {cur : Cursor}
    {q : Request n} {q' : Request n'} {pf pf' : Vectors.Proof}
    {op : Opening n} {op' : Opening n'} {reg : ArgumentsAt α}
open Notice.Headers (Session)
open HayateGeometry (tables stride)
open HayateLocations (keyCount perGate)
variable {left right : ArgumentsAt α} {h : Session v k} {mid dest origin : Cursor}
    {stop : MachineCode.Erasure.State α T} {xs ys : List Wire.Bytes}

/-- On the switching side, a rotation with this many commitments
would require more rows than the port can hold. -/
theorem PortReply.switching_bound (reply : PortReply T obj a w right dest)
    (roots : right.roots = Values.roots (Roster.order h false)) :
    right.layouts.tag = 0 ∧ k ≤ 38 := by
  obtain ⟨n,b,v',k',f,op,rfl,_,pass,_⟩ := reply
  have same := (pass.opens.root_count roots).trans (HayateParentRoots.key_size _ _)
  cases b
  case true =>
    have shape : HayateGeometry.Rotation v' k' op.request.plan := pass.profile.shape
    have large := (switch_count_overlap (shape.count.symm.trans same)).2.1
    have small := rotation_capacity (q := op.request) shape
    omega
  have shape : HayateGeometry.Switching k' op.request.plan := pass.profile.shape
  have len := shape.size.trans (shape.count.symm.trans same)
  have limit := op.request.width.isLt
  have size := op.request.size
  unfold keyCount at len
  exact ⟨pass.opens.layout,by omega⟩

/-- The two root vectors determine the layout checks except at a single
overlap. There a single bit distinguishes a switch from a rotation. -/
structure RootChecks (h : Session v k) (left right : ArgumentsAt α) : Prop where
  main : left.roots = Values.roots (Roster.order h true)
  key : right.roots = Values.roots (Roster.order h false)
  overlap : v = .prefixed → k = 19 → left.layouts.tag = 1
  offset : k = 1 → right.keyTable = some (if v = .fused then 14 else 26)

theorem RootChecks.registers (checks : RootChecks h left right)
    (positive : 1 ≤ k) (first : PortReply T obj a w left mid)
    (second : PortReply T obj a w right dest) : Registers h left right := by
  obtain ⟨plain,small⟩ := second.switching_bound checks.key
  refine ⟨checks.main,checks.key,?_,plain,checks.offset⟩
  obtain ⟨n,b,v',k',f,op,rfl,_,pass,_⟩ := first
  have same := (pass.opens.root_count checks.main).trans (HayateParentRoots.size _ _)
  cases b
  · have shape : HayateGeometry.Switching k' op.request.plan := pass.profile.shape
    obtain ⟨version,_,overlap⟩ := switch_count_overlap (same.symm.trans shape.count)
    have tag := pass.opens.layout.symm.trans (checks.overlap version (overlap small))
    contradiction
  have shape : HayateGeometry.Rotation v' k' op.request.plan := pass.profile.shape
  obtain ⟨rfl,rfl⟩ := rotation_count_unique positive (rotation_capacity (q := op.request) shape)
    (shape.count.symm.trans same)
  exact pass.opens.height pass.profile positive

theorem Balanced.registers (path : Balanced obj a w origin stop)
    (receipt : MachineCode.Erasure.watch stop = CallLog.pair left right xs ys)
    (checks : RootChecks h left right) (positive : 1 ≤ k) : Registers h left right := by
  obtain ⟨_,_,_,first,_,second⟩ := path.pair receipt
  exact checks.registers positive first second

end Caller
end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
