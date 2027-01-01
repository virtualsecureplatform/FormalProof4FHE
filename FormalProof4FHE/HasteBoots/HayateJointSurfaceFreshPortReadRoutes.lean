module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshPortData

@[expose] public section
/-! Show that all successful routes through either PCS wrapper use the data read from the Rust heap. -/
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
variable {read : PortReader α}

def ReadsPorts (table : Router α T) (read : PortReader α) :=
  ∀ i j x mem req c, port i j = true → table.select i j x mem req ≠ .reject →
    read mem req.values =
      some (PortData.fields (argumentsAt (boundCall c (table.select i j x mem req)) x.1))

theorem atPort_reads (sel : Choice α T i j mem req)
    (here : port i j = true) (yes : (atPort read sel).method st ≠ .reject) :
    read mem req.values =
      some (PortData.fields (argumentsAt (boundCall c ((atPort read sel).method st)) st.1)) := by
  cases sel with
  | reject => exact False.elim (yes rfl)
  | silent ordinary | script ordinary => rw [port,ordinary] at here; contradiction
  | port verified marker inner b v k n args reply =>
    cases got : read mem req.values with
    | none =>
      simp only [atPort,got,Choice.method] at yes
      exact False.elim (yes rfl)
    | some data => simp only [atPort,got,Choice.method,boundCall,PortData.read_back]

theorem reads_installed (radix : Radix) (other : Other) (ad : StatementAdapters)
    (r : RosterMethods) (read : PortReader α) (svc : Services α T) :
    ReadsPorts (assembled radix other
      (withComparison (withAdapters ad (withRosters r (withPortReader read svc))))) read := by
  intro i j x mem req c here yes
  simp only [port,Cells.deferred,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at here
  rcases here with ⟨rfl|rfl,rfl⟩
  · exact atPort_reads (st := x) (c := c) (svc.select plainEntry.id 0 x mem req) rfl yes
  · exact atPort_reads (st := x) (c := c) (svc.select liftEntry.id 0 x mem req) rfl yes

theorem port_live (ok : table.Handles obj setup w device)
    (hit : (monitored table obj setup w device).foreign i j start mem req = some (ans,stop)) :
    table.select i j (project start) mem req ≠ .reject := by
  obtain ⟨⟨r,z⟩,ret,_⟩ := Option.map_eq_some_iff.mp hit
  obtain ⟨tag,resp⟩ := ok.response _ _ _ _ _ _ _ ret
  intro h
  rw [h] at resp
  cases resp

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
