module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLimitVectorEdges

@[expose] public section
/-! Follow the vector loan across output_reset and calculate the change caused by push. -/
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
open HayateRustUllbcEffects (effects)
open HayateRustUllbcRelocate (map_eq)
open Loop (outgoing outgoing_step)
variable {fuel depth s : Nat} {x y : S} {ans : Reply}
    {ev : Receipt} {p : Passage S} {ps : List (Passage S)} {pc : Option Nat}
    {rule : Nat → Heap → Nat → Prop}

theorem vector_growth (call : pushSources mem xs = some ans)
    (ptr : xs[0]? = some (Parents.localPointer 3)) (vec : mem (.localSlot 3) = .vector rows)
    (update : effects mem xs ans.changes = some after) :
    ∃ v, after (.localSlot 3) = .vector (rows ++ [v]) := by
  unfold pushSources at call
  split at call <;> try contradiction
  rename_i addr v
  simp only [List.getElem?_cons_zero,Parents.localPointer,Option.some.injEq,
    Datum.pointer.injEq,and_true] at ptr
  subst addr
  rw [Addr.load,vec] at call
  cases call
  have result : replace mem (.localSlot 3) (.vector (rows ++ [v])) = after :=
    Option.some.inj update
  exact ⟨v,by rw [←result,root_eq]⟩

theorem VectorMethods.extended (methods₀ : VectorMethods lib)
    (step : Transition lib 62 20 mem after)
    (vec : mem (.localSlot 3) = .vector rows) (ptr : mem (.localSlot 34) = Parents.localPointer 3) :
    ∃ v, after (.localSlot 3) = .vector (rows ++ [v]) := by
  obtain ⟨p,_,_,valid,here,rfl,rfl⟩ := step
  obtain ⟨ev,hit,_,sent,placed,_⟩ := Loop.produced (d := 33) (fn := 1704)
    (by decide +kernel) valid here
  obtain ⟨m,prepared⟩ := prepared_at valid here hit
  have arg := ((prepared.ops.kept (keep := [34]) (by decide +kernel)).slot_eq
    List.mem_cons_self).trans ptr
  have held := ((prepared.saved [3] (by decide +kernel)).slot_eq List.mem_cons_self).trans vec
  have called := valid.called
  rw [hit] at called
  obtain ⟨_,call⟩ := called.visible
  rw [placed,away (by decide)]
  exact vector_growth (methods₀.append _ _ _ _ _ sent)
    ((prepared.moved 0 34 (by decide +kernel)).trans (congrArg some arg)) held call.changed

theorem VectorMethods.loan (methods₀ : VectorMethods lib)
    (step : Transition lib 62 19 mem after) :
    after (.localSlot 3) = mem (.localSlot 3) ∧
    after (.localSlot 34) = Parents.localPointer 3 := by
  obtain ⟨_,ops,safe⟩ := methods₀.output.exit methods₀.iter.clean step (by decide +kernel)
  exact ⟨(safe.slot_eq (by decide)).trans
    ((ops.kept (keep := [3]) (by decide +kernel)).slot_eq List.mem_cons_self),
    (safe.slot_eq (by decide)).trans
      (ops.set (idx := 7) (len := 1) (by decide +kernel) (fun _ => rfl))⟩


end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
