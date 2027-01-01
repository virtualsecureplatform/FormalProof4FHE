module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshPortRoles

@[expose] public section
/-! Determine the public API variant for every visited rotation, handoff and switching frame. -/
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
open Erasure (Base State watch project)
open Logged (Router)
open HayateRustCalls (Value)
open HayateDesign (Setup)
open InputIndexedOracle (World)
open Loop.Wiring.Prelude (Radix Other)
variable {T : Type} {obj : Setup → Bool → Value α} {setup : Setup} {w : World}
    {device : Imports (Base T)} {table : Router α T} {start stop mid : State α T}
    {point : Decode α (State α T)} {machine : Imports (State α T)}
    {input : Input α (State α T)} {step₀ : Passage (State α T)}
    {path : List (Passage (State α T))} {ev : Receipt} {reg : ArgumentsAt α}
    {svc : Cells.Services α T} {radix : Radix} {other : Other}
    {name : String} {P : Nat → ArgumentsAt α → Prop}
open HayateRustAccepted (Surface)
variable {plan : HayateRustFlow.Plan} {lines : List (Line α (State α T))} {line : Line α (State α T)}
    {k l offset : Nat} {target : Target} {lift : Bool} {cells : PortCells}
open HayateRustVerifiers (role)
variable {s : Surface} {b : Bool}

def onRoute (s : Surface) : Nat → Bool
  | 0 | 5 | 17 | 19 => s == .direct16
  | 1 | 6 => s == .batch16
  | 2 => s == .wired17
  | 3 | 4 | 7 => s == .nand17 || s == .wired17
  | 18 | 20 => s != .direct16
  | 31 | 32 | 33 | 34 => false
  | _ => true

def variantEdge (i j : Nat) (fn : HayateRustUllbc.Target) :=
  (route i j fn).all fun k =>
    [Surface.direct16,.batch16,.nand17,.wired17].all fun s => !onRoute s i || onRoute s k

def variantBlock (i : Nat) (b : HayateRustUllbc.BasicBlock) :=
  match b.exit with
  | .call inv .. => variantEdge i b.number inv.func
  | _ => true

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 74000 in
theorem variant_table :
    (List.range count).all (fun i => (sourceBody i).blocks.all (variantBlock i)) = true := by
  decide +kernel

theorem variant_step {block : HayateRustUllbc.BasicBlock} {inv : HayateRustUllbc.Invocation}
    {normal failure : Nat} (top : i < count) (hit : source i j = some block)
    (last : block.exit = .call inv normal failure) (target : route i j inv.func = some k)
    (start : onRoute s i = true) : onRoute s k = true := by
  have found := List.all_eq_true.mp (List.all_eq_true.mp variant_table i (List.mem_range.mpr top))
    block (List.mem_of_find?_eq_some hit)
  simp only [variantBlock,last,variantEdge,number hit,target,Option.all_some] at found
  have h := List.all_eq_true.mp found s (by cases s <;> simp)
  simpa only [start,Bool.not_true,Bool.false_or] using h

theorem reached_variant (reach : Reach lib pick entry i x mem xs ans y a) :
    onRoute entry.api i = true := by
  induction reach with
  | first => cases entry.api <;> rfl
  | @child fuel depth i k x y mem post xs ans a ps p ref ev _ frame pass trace seen
      called link event ih =>
    have valid := (show Occurs ps p.number p from ⟨seen,rfl⟩).valid trace
    obtain ⟨ev',hit,recorded,_⟩ := valid.real frame.top link called
    cases Option.some.inj (hit.symm.trans event)
    have go := valid.called
    rw [hit] at go
    obtain ⟨⟨_,_,term⟩,arg⟩ := go.visible
    have coded := coherent frame.top valid.hit term
    obtain ⟨result,_⟩ := private_call coded arg.prepared (reports coded recorded) link
    exact variant_step frame.top valid.hit term ((resolved i p.number arg.prepared).symm.trans result) ih

theorem variant_role (active : onRoute s i = true) (index : roleAt n i) :
    i = role (n == 0) s.kind := by
  rcases index with ⟨rfl,rfl | rfl | rfl⟩ | ⟨rfl,rfl | rfl⟩ <;>
    cases s <;> first | rfl | contradiction

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
