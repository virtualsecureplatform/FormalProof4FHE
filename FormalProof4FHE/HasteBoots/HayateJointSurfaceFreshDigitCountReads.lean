module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshDigitCountEdge

@[expose] public section
/-! Exact vector length and indexing reads for the two switch verifiers. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustUllbcHeap (Datum Heap Root)
open HayateRustUllbcHeap renaming Address → Addr
open HayateRustUllbcCall (Reply Request)
open HayateRustAccepted (Surface)
open HayateRustRoles (singleGate)
open HayateRustCalls (Call)
open HayateRustSource (count)
noncomputable section
set_option maxHeartbeats 6800000
set_option maxRecDepth 62000
namespace MachineCode.Blocks.Fresh
open Parents (Before)
open Loop (overwrite producer signal unequal same_value)
open Loop.Wiring renaming Kept → SavedSlots, Outer → OuterRef
open Loop.Wiring (Wired taken keyState keyFixed keyBody)
open Loop.Wiring.Prelude (Transition Walk Radix Other)
open Loop.Wiring.Prelude renaming Methods → PreludeMethods
open Loop.Wiring.Scratch (Hop Protected safeAt plainStep)
variable {α S : Type} {i j k l d n t u fn slot src dst : Nat}
    {lib : Imports S} {mem origin after m₀ m₁ m₂ m₃ : Heap}
    {xs rows digits : List Datum} {ptr : Addr} {api : Surface} {packet : Datum}
    {radix : Radix} {other : Other} {keep pcs : List Nat}
    {pick : Decode α S} {entry : Input α S} {solo : Bool}
open HayateRustUllbcEval (vectorLen)

def vecLen : PureFn := fun m xs => (Loop.StdLib.length m xs).map Reply.value
def vecIndex : PureFn := fun m xs => (Loop.StdLib.index m xs).map Reply.value

theorem ReadOnlyAt.apply_wired {f : PureFn} (reader : ReadOnlyAt lib i j f)
    (tr : Transition lib i j mem after) (pc : producer i j = some (d,fn))
    (wire : Wired i j mem xs keep) (fresh : d ∉ keep) :
    ∃ m, SavedSlots keep mem m ∧ SavedSlots keep mem after ∧ f m xs = some (after (.localSlot d)) := by
  obtain ⟨p,_,_,valid,num,rfl,rfl⟩ := tr
  obtain ⟨ev,call,put⟩ := read_only_call reader valid num pc
  obtain ⟨args,kept⟩ := wire.live valid num call.event
  refine ⟨_,kept,put.symm ▸ kept.write _ fresh,?_⟩
  rw [←args,call.stored]
  exact call.value

theorem ReadOnlyAt.vec_length (reader : ReadOnlyAt lib i j vecLen)
    (tr : Transition lib i j mem after) (pc : producer i j = some (d,fn))
    (wire : Wired i j mem [.pointer ptr none] []) (out : OuterRef ptr)
    (data : ptr.load mem = some (.vector rows)) : Loop.Word after d rows.length := by
  obtain ⟨_,kept,_,len⟩ := reader.apply_wired tr pc wire (by simp)
  have actual := (kept.load out).trans data
  simp only [vecLen,Loop.StdLib.length,vectorLen,Datum.target,actual,Option.bind_eq_bind,
    Option.bind_some] at len
  split at len
  · exact ⟨(Option.some.inj len).symm,by assumption⟩
  contradiction

theorem ReadOnlyAt.vec_index (reader : ReadOnlyAt lib i j vecIndex)
    (tr : Transition lib i j mem after) (pc : producer i j = some (d,fn))
    (wire : Wired i j mem [.pointer ptr none,.bits n] []) (out : OuterRef ptr)
    (data : ptr.load mem = some (.vector rows)) :
    n < rows.length ∧ after (.localSlot d) = .pointer (.element ptr n) none ∧
      ptr.load after = some (.vector rows) := by
  obtain ⟨_,kept,saved,idx⟩ := reader.apply_wired tr pc wire (by simp)
  have actual := (kept.load out).trans data
  simp only [vecIndex,Loop.StdLib.index,actual,Option.bind_eq_bind,Option.bind_some] at idx
  split at idx
  · exact ⟨by assumption,(Option.some.inj idx).symm,(saved.load out).trans data⟩
  contradiction

structure CountMethods (lib : Imports S) : Prop where
  std : Loop.StdLib.Realizes lib
  safe : Protected lib
  single : ReadOnlyAt lib 19 49 vecLen
  row : ReadOnlyAt lib 20 153 vecIndex
  size : ReadOnlyAt lib 20 155 vecLen

theorem OnEdge.count_hop (edge : OnEdge lib i j dst mem after) (methods : CountMethods lib) :
    Hop i j dst mem after := by
  obtain ⟨⟨p,fuel,depth,valid,loc,step,pre,post⟩⟩ := edge
  exact ⟨S,lib,p,fuel,depth,methods.std,methods.safe,valid,loc,step,pre,post⟩

theorem scan_read_only {m : Heap} {ans : Reply} (name : fn = 86 ∨ fn = 156)
    (ok : Loop.StdLib.apply fn m xs = some ans) : ans.changes = [] := by
  rcases name with rfl | rfl
  · change Loop.StdLib.length m xs = some ans at ok
    unfold Loop.StdLib.length at ok
    split at ok <;> try contradiction
    obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    split at ok <;> cases ok
    rfl
  change Loop.StdLib.index m xs = some ans at ok
  unfold Loop.StdLib.index at ok
  split at ok <;> try contradiction
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok <;> try contradiction
  split at ok <;> cases ok
  rfl

theorem CountMethods.scan_saved (methods : CountMethods lib)
    (step : Transition lib i j mem after) (pc : producer i j = some (d,fn))
    (label : Loop.StdLib.site i j = some fn) (name : fn = 86 ∨ fn = 156)
    (held : Parents.keeps keep i j = true) (fresh : d ∉ keep) :
    SavedSlots keep mem after := by
  obtain ⟨p,_,_,valid,num,rfl,rfl⟩ := step
  obtain ⟨ev,event,decl,sent,placed,_⟩ := Loop.produced pc valid num
  have empty := scan_read_only name (methods.std _ _ _ _ _ _ _ _ label decl sent)
  have visible := valid.called
  rw [event] at visible
  obtain ⟨_,call⟩ := visible.visible
  have update := call.changed
  rw [empty] at update
  have same : ev.taken = ev.written := Option.some.inj update
  obtain ⟨_,args⟩ := prepared_at valid num event
  rw [placed,←same]
  exact (args.saved _ held).write _ fresh

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
