module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshScheduling

@[expose] public section
/-! Relate each successful pure transition to its prepared arguments, result and retained memory. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustCalls (Call)
open HayateRustMir (Tick SiteRef)
open HayateRustUllbcHeap (Datum Heap)
open HayateRustUllbcHeap renaming Address → Addr
open HayateRustUllbcCall (Reply Request prepare)
open HayateRustUllbcRelocate (push value)
open HayateRustUllbcRelocate renaming address → migrate
open HayateRustAccepted (Surface)
open HayateRustEntry (Entry)
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 30000

namespace MachineCode.Blocks.Fresh
open Parents (Locals carries keeps moved_slot Sends Before)
open Loop.Wiring (Kept Outer)
open Loop.Wiring.Scratch (locals_kept prepared_kept)
variable {α S : Type} {i j k n d fuel depth : Nat} {a : Call α}
    {lib : Imports S} {pick : Decode α S} {entry : Input α S}
    {x y : S} {mem post after taken middle : Heap} {xs : List Datum} {ans : Reply}
    {p : Passage S} {ps : List (Passage S)} {ev : Receipt} {lift : Bool}
    {keep : List Nat} {ptr : Addr} {raw : Datum} {cells : PortCells}
open HayateRustUllbcMirror (Mirror)
open HayateRustUllbcRelocate (map_eq)
variable {ys : List Datum} {req : Request}
open Loop (overwrite Incoming uniqueFrom)
open Loop.Wiring.Prelude (observedSlot Transition)
open Parents (apart reborrow)
variable {m₁ m₂ m₃ m₄ m₅ m₆ : Heap} {err : Datum} {f : PureFn}
variable {bs : BorrowSite} {s : ScheduleSite} {fn : Nat} {rows : List Datum}
def keepsArgs (keep : List Nat) (i j : Nat) :=
  (source i j).any fun b => match b.exit with
    | .call inv .. => Loop.Wiring.Scratch.direct inv.func &&
        inv.args.all (Loop.Wiring.Scratch.allowed keep)
    | _ => false

structure PureStep (i j d : Nat) (f : PureFn) (mem after middle : Heap) (ev : Receipt) :
    Prop extends PreparedAt i j mem middle ev where
  arguments : ∀ keep, keepsArgs keep i j = true → Loop.Wiring.Kept keep middle ev.taken
  answer : f ev.taken ev.request.values = some ev.answer.value
  post : after = HayateRustUllbcStore.replace ev.taken (.localSlot d) ev.answer.value
  stored : after (.localSlot d) = ev.answer.value

theorem pure_step (step : Transition lib i j mem after) (reader : ReadOnlyAt lib i j f)
    (pc : Loop.producer i j = some (d,fn)) :
    ∃ m ev, PureStep i j d f mem after m ev := by
  obtain ⟨p,_,_,valid,here,rfl,rfl⟩ := step
  obtain ⟨e,r,eq⟩ := read_only_call reader valid here pc
  obtain ⟨m,args⟩ := prepared_at valid here r.event
  refine ⟨m,e,args,?_,r.value,eq,r.stored⟩
  intro keep safe
  subst j
  have hit := valid.called
  rw [r.event] at hit
  obtain ⟨⟨_,_,exit⟩,call⟩ := hit.visible
  simp only [keepsArgs,valid.hit,Option.any_some,exit,Bool.and_eq_true] at safe
  obtain ⟨b,atPC,done⟩ := args.ops
  rw [valid.hit,Option.some.injEq] at atPC
  subst b
  rw [valid.localRun,Option.some.injEq] at done
  subst m
  exact prepared_kept call.prepared safe.1 safe.2

theorem PureStep.kept (step : PureStep i j d f mem after middle ev)
    (safe : keeps keep i j = true) (diff : d ∉ keep) : Loop.Wiring.Kept keep mem after := by
  rw [step.post]
  exact (step.saved _ safe).write _ diff

theorem deref_local (read : derefVec mem xs = some raw)
    (arg : xs[0]? = some (.pointer (.root (.localSlot n)) none)) :
    ∃ rows, mem (.localSlot n) = .vector rows ∧
      raw = .pointer (.root (.localSlot n)) (some rows.length) := by
  cases xs with
  | nil => contradiction
  | cons x tail =>
    have head : x = _ := Option.some.inj arg
    subst x
    cases tail with
    | cons => contradiction
    | nil =>
      simp only [derefVec,Loop.StdLib.sliceView,Addr.load] at read
      cases eq : mem (.localSlot n) <;> rw [eq] at read <;> try contradiction
      exact ⟨_,rfl,(Option.some.inj read).symm⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
