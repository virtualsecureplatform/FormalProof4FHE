module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshRoleFrames

@[expose] public section
/-! Recover the actual result of the inlined version comparison at block zero. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustCalls (Call Model Guard Expr)
open HayateRustMir (Method Tick Register SiteRef events Walk)
open HayateRustOperands (Journal Ready evaluate)
open HayateRustAvailable (Timely Timeline Available Needed)
open HayateRustDataFlow (Stable Mode)
open HayateRustSimulation (Permitted accepting)
open HayateRustUllbcHeap (Datum Heap)
open HayateRustUllbcCall (Reply)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 30000

namespace MachineCode.Blocks.Fresh
variable {α S : Type} {i j n fuel depth : Nat} {a c : Call α} {m : Model α}
    {reg : Journal α} {ref : SiteRef} {r : Register} {code : Method}
    {ticks before rest more : StepsOf α S} {g : Guard} {mode : Mode}
    {span : HayateRustRun.Span α S} {es : List Expr}
    {lib : Imports S} {pick : Decode α S} {entry : Input α S}
    {x y : S} {mem post : Heap} {xs : List Datum} {ans : Reply}
    {p : Passage S} {pre ps tail : List (Passage S)}
open HayateRustFlow (Follows Event Plan)
open HayateRustRun (Line Across Effects)
open HayateRustCalls (Target)
open HayateRustSimulation (events_append events_test)
variable {D : Type} {mark : D} {ts : List (Tick D)} {pc : Option Nat}
    {es₀ : List (Line α S)} {e : Line α S}
open Erasure (Base State watch written)
open Logged (Router)
open HayateRustCalls (Value)
open HayateDesign (Setup)
open InputIndexedOracle (World)
variable {T : Type} {obj : Setup → Bool → Value α} {setup : Setup} {w : World}
    {device : Imports (Base T)} {table : Router α T} {start stop : State α T}
    {point : Decode α (State α T)} {fx : Effects α S} {target : Target}
open HayateRustAccepted (Surface)
open HayateRustFlow (Stage)
variable {plan : HayateRustFlow.Plan} {st : Stage} {name : String}
    {em : Emission α (Base T)} {ts : List (Line α (State α T))}
open Loop.Wiring.Prelude (Radix Other)
open Cells (Services)
open Erasure (Book decorate)
variable {s : Surface} {svc : Services α T} {radix : Radix} {other : Other}
    {initial : Base T} {machine : Imports (State α T)}
open HayateRustVerifiers (role)
open HayateRustEntry (Entry)
variable {k l : Nat} {v : Entry}
open HayateRustUllbc (BasicBlock)
open HayateRustUllbcHeap renaming Address → Addr
open HayateRustUllbcRelocate (value push)
open Parents (Main InputKey Configuration Front ambient)
variable {packet : Datum} {after : Heap} {idx version : Nat}

def VersionSite (i : Nat) :=
  ∃ raw : BasicBlock, source i 0 = some raw ∧ quiet raw.exit = true ∧
    ∀ m, localReports () (siteHooks i 0) m raw.body =
      [.call ⟨1,0,0⟩ (observe m 6 == 0) ()]

theorem version_site (v : Entry) : VersionSite (role true v) := by
  cases v <;> exact ⟨_,rfl,rfl,fun _ => rfl⟩

theorem entry_step (trace : Execution (handler lib fuel depth) lib.cleanup i post y
    (some 0) mem x ps) : ∃ p ∈ ps, p.Valid (handler lib fuel depth) lib.cleanup i ∧
      p.number = 0 ∧ p.mem = mem := by
  generalize init : some (0 : Nat) = pc at trace
  cases trace with
  | done => contradiction
  | cons ok _ => exact ⟨_,List.mem_cons_self,ok,(Option.some.inj init).symm,rfl⟩

theorem version_read (boundary : Cells.Boundary lib)
    (run : VisitedFrame lib pick entry fuel depth (role true v) x mem xs post ans y a ps) :
    Loop.signal (role true v) 0 6 (enter (role true v) mem xs) = some 0 := by
  obtain ⟨_,frame,ret,trace⟩ := run
  have order := raw_order boundary frame ret trace (fun _ => ()) ()
  obtain ⟨p,member,valid,zero,first⟩ := entry_step trace
  obtain ⟨raw,hit,pure,report⟩ := version_site v
  have same := valid.hit
  rw [zero,hit] at same
  cases Option.some.inj same
  have seen : Tick.call ⟨1,0,0⟩ (observe p.middle 6 == 0) () ∈
      journal (role true v) (fun _ => ()) ps := by
    refine List.mem_flatMap.mpr ⟨p,member,?_⟩
    rw [Passage.notes,Passage.assignments,zero,report]
    exact List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)
  have result : (observe p.middle 6 == 0) = true :=
    order.passed ⟨1,_,()⟩ (List.mem_flatMap.mpr ⟨_,seen,List.mem_cons_self⟩)
  rw [Loop.signal,hit,Option.bind_eq_bind,Option.bind_some,ite_eq_left pure,←first,
    valid.localRun]
  exact congrArg some (beq_iff_eq.mp result)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
