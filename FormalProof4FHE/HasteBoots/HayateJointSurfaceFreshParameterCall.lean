module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshParameterRecord

@[expose] public section
/-! Read the installed parameters result at the actual call and follow its loan into the inner verifier. -/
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
open Loop.Wiring.Prelude (ReadOnly clear)
variable {q : Passage S} {m₇ : Heap}
variable {e : Receipt} {z : Heap} {rs : ScheduleRefs}
open HayateRustVerifiers (role)
variable {b : Bool} {v : Entry} {r : Passage S}
variable {idx : Nat} {w : Heap}
open Parents (Nested ambient outer_push Foreign Existing walk_kept retain)
open Loop.Wiring.Prelude (Walk Other)
open HayateRustUllbcEffects (base)
variable {a₀ a₁ : Addr} {origin : Heap} {api : Surface} {ℓ : Nat} {num : Option Nat}
theorem ParameterMethods.stored (methods : ParameterMethods lib)
    (parent : i = 0 ∨ i = 1 ∨ i = 4)
    (step : Transition lib i 48 mem after) (ref : mem (.localSlot 1) = .pointer ptr none) :
    after (.localSlot 51) = parameterRecord ptr := by
  have wire : Loop.Wiring.Wired i 48 mem [.pointer ptr none] [] := by
    rw [←overwrite ref]
    rcases parent with rfl | rfl | rfl <;> exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  obtain ⟨p,_,_,valid,here,rfl,rfl⟩ := step
  obtain ⟨ev,call,_⟩ := read_only_call (methods i parent) valid here (d := 51) (fn := 22)
    (by rcases parent with rfl | rfl | rfl <;> rfl)
  have eq := call.value
  rw [(wire.live valid here call.event).1] at eq
  exact call.stored.trans (Option.some.inj eq.symm)

set_option maxHeartbeats 46000000 in
theorem ParameterMethods.position (methods : ParameterMethods lib)
    (parent : i = 0 ∨ i = 1 ∨ i = 4) (safe : Foreign lib)
    (ref : mem (.localSlot 1) = .pointer ptr none)
    (call : Nested lib i 51 k mem after) :
    ambient k mem after ∧ after (.allocation 102) = value push (parameterRecord ptr) ∧
      after (.localSlot 1) = .pointer (.root (.allocation 102)) none := by
  obtain ⟨endMem,prior,sent⟩ := call
  have walk : Walk lib i Parents.batchPath mem endMem := by
    rcases parent with rfl | rfl | rfl
    · exact prior.v16_path
    · exact prior.batch16_path
    exact prior.general_path
  rw [show Parents.batchPath =
    [0,2,4,6,8,9,12,16,19,21,23,26,30,33,35,37,39,40,41,42,44] ++ [48] from rfl] at walk
  obtain ⟨m,front,rest⟩ := walk.split
  have saved := walk_kept (keep := [1]) front safe
    (by rcases parent with rfl | rfl | rfl <;> decide +kernel)
  have held := retain (keep := []) rest.single safe
    (by rcases parent with rfl | rfl | rfl <;> rfl)
  have record := methods.stored parent rest.single ((saved.slot_eq (by decide)).trans ref)
  obtain ⟨mid,t,ys,body,quiet,rfl,args⟩ := sent.unpack (keep := [51])
    (by rcases parent with rfl | rfl | rfl <;> rfl)
  have arg : mid (.localSlot 49) = .pointer (.root (.localSlot 51)) none := by
    apply body.set (idx := 1) (len := 2)
    · rcases parent with rfl | rfl | rfl <;> rfl
    intro _
    rcases parent with rfl | rfl | rfl <;> rfl
  have copy : ambient k mem (enter k t ys) :=
    ⟨t,ys,((saved.thin (by simp)).trans held).trans (quiet.thin (by simp)),rfl⟩
  refine ⟨copy,?_,?_⟩
  · exact (mirror k t ys (.localSlot 51)).trans
      (congrArg (value push) ((quiet.slot_eq (by decide)).trans record))
  exact (args 0 49 (by rcases parent with rfl | rfl | rfl <;> rfl)).trans
    (congrArg (value push) arg)

theorem ParameterMethods.inner (methods : ParameterMethods lib)
    (parent : i = 0 ∨ i = 1 ∨ i = 4) (safe : Foreign lib) (data : BundleRows mem num)
    (call : Nested lib i 51 k mem after) : ParameterRows after num := by
  obtain ⟨addr,ref,rows⟩ := data
  obtain ⟨copy,stored,arg⟩ := methods.position parent safe ref call
  exact parameter_frame rows copy stored arg

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
