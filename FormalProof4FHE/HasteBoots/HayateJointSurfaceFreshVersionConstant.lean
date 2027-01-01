module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshVersionLoad

@[expose] public section
/-! The Rust globals follow the same frames as the borrowed packet through each adapter. -/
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
open Loop.Wiring (Kept Outer)
open Loop.Wiring.Scratch (operation splitSteps locals_kept)
open HayateRustUllbcStore (replace)
open HayateRustUllbcMove (take)
open HayateRustUllbc (Place)
variable {slotTy ty decl gidx expected actual : Nat} {ptr : Addr}

theorem ambient_constant (saved : ambient i mem after)
    (word : mem (.global idx) = .bits version) : after (.global idx) = .bits version := by
  obtain ⟨curr,vs,kept,rfl⟩ := saved
  exact (mirror i curr vs (.global idx)).trans
    (congrArg (value push) ((kept.globals idx).trans word))

def Retains (idx version i : Nat) (mem : Heap) :=
  i ∈ [0,1,2,3,4,5,6,7] → mem (.global idx) = .bits version

theorem preserves_constant {callee : Nat}
    (front : Front s packet k i mem) (prev : Retains idx version i mem)
    (safe : Parents.Foreign lib) (allowed : Parents.allowed i j callee = true)
    (step : Parents.Nested lib i j callee mem after) : Retains idx version callee after := by
  intro relevant
  simp only [List.mem_cons,List.not_mem_nil,or_false] at relevant
  rcases relevant with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (front.firstDirect (beq_iff_eq.mp allowed)).elim
  · exact (front.firstBatch (beq_iff_eq.mp allowed)).elim
  · exact (front.firstWired (beq_iff_eq.mp allowed)).elim
  · simp only [Parents.allowed,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at allowed
    rcases allowed with ⟨rfl,rfl⟩ | impossible
    · obtain ⟨_,⟨_,key,_⟩,_,_,ptr⟩ := front.wired rfl
      exact ambient_constant (step.wired safe key ptr).storage (prev (by decide))
    exact (front.firstPrefix impossible).elim
  · simp only [Parents.allowed,Bool.and_eq_true,beq_iff_eq] at allowed
    obtain ⟨rfl,rfl⟩ := allowed
    obtain ⟨_,⟨_,key,_⟩,_,_,ptr⟩ := front.nand rfl
    exact ambient_constant (step.v17 safe key ptr).storage (prev (by decide))
  · simp only [Parents.allowed,Bool.and_eq_true,beq_iff_eq] at allowed
    obtain ⟨rfl,rfl⟩ := allowed
    obtain ⟨_,⟨_,key,_⟩,_,_,ptr⟩ := front.single rfl
    exact ambient_constant (step.v16 safe key ptr).storage (prev (by decide))
  · simp only [Parents.allowed,Bool.and_eq_true,beq_iff_eq] at allowed
    obtain ⟨rfl,rfl⟩ := allowed
    obtain ⟨_,⟨⟨_,key,_⟩,_,_,ptr⟩,bounds⟩ := front.batch rfl
    exact ambient_constant (step.batch16 safe key ptr bounds).1.storage (prev (by decide))
  · simp only [Parents.allowed,Bool.and_eq_true,beq_iff_eq] at allowed
    obtain ⟨rfl,rfl⟩ := allowed
    obtain ⟨_,⟨_,key,_⟩,_,_,ptr⟩ := front.general rfl
    exact ambient_constant (step.general safe key ptr).storage (prev (by decide))

theorem reached_constant (safe : Parents.Foreign lib)
    (init : Parents.Seed entry.api entry.gates entry.heap packet k)
    (fixed : value push packet = packet)
    (word : Port.entered entry.api entry.gates entry.heap (.global idx) = .bits version)
    (reached : Reach lib pick entry i x mem xs ans y a) :
    Retains idx version i (enter i mem xs) := by
  have all := Parents.invariant
    (P := fun i m => Front entry.api packet k i m ∧ Retains idx version i m)
    ⟨init.front,fun _ => word⟩ (fun _ _ _ _ _ _ edge call prev =>
      ⟨prev.1.next edge call safe fixed,preserves_constant prev.1 prev.2 safe edge call⟩) reached
  exact all.2.2

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
