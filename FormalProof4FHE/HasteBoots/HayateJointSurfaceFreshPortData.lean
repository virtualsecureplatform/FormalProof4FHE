module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshPortOriginTree

@[expose] public section
/-! Read the four opening payload arguments at the actual PCS boundary before invoking the deferred reader. -/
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
open HayateRustUllbcCall (Request)
open Cells (Choice Services)
open HayateLocations (Version)
variable {req : Request} {st : Base T} {k : Nat} {b : Bool} {v : Version}
    {ad : StatementAdapters} {rosters : RosterMethods}

structure PortData (α : Type) where
  roots : Value α
  stages : Value α
  layouts : Value α
  proof : Value α

abbrev PortReader (α : Type) := Heap → List Datum → Option (PortData α)

def PortData.apply (data : PortData α) (c : Call α) : Call α :=
  { c with arg := fun
      | 2 => data.roots
      | 3 => data.stages
      | 4 => data.layouts
      | 5 => data.proof
      | i => c.arg i }

def PortData.fields (reg : ArgumentsAt α) : PortData α :=
  ⟨reg.roots,reg.stages,reg.layouts,reg.proof⟩

theorem PortData.read_back (data : PortData α) (c : Call α) (cur : HayateFlow.Cursor) :
    PortData.fields (argumentsAt (data.apply c) cur) = data := rfl

theorem PortData.unchanged (data : PortData α) (c : Call α) (cur : HayateFlow.Cursor)
    (same : PortData.fields (argumentsAt c cur) = data) : data.apply c = c := by
  subst data
  have eq : ((PortData.fields (argumentsAt c cur)).apply c).arg = c.arg := by
    funext i
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | _+6 => rfl
  exact congrArg (fun args => { c with arg := args }) eq

/-- The service supplies the setup and receiver as before. A port
request must decode. The reader has no access to the submitted header
or to the correctness predicate. -/
def atPort (read : PortReader α) : Choice α T i j mem req → Choice α T i j mem req
  | .port verified marked inner b v k n c reply =>
    match read mem req.values with
    | none => .reject
    | some data => .port verified marked inner b v k n (data.apply c) reply
  | ordinary => ordinary

def withPortReader (read : PortReader α) (svc : Services α T) : Services α T :=
  { svc with select := fun i j x m q => atPort read (svc.select i j x m q) }

variable {read : PortReader α}

theorem port_consistent {verified marked inner} {reply}
    (same : read mem req.values = some (PortData.fields (argumentsAt c st.1))) :
    atPort read (.port (α := α) (T := T) (i := i) (j := j) (mem := mem) (req := req)
      verified marked inner b v k n c reply) =
      .port verified marked inner b v k n c reply := by
  simp only [atPort,same,PortData.unchanged _ c st.1 rfl]

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
