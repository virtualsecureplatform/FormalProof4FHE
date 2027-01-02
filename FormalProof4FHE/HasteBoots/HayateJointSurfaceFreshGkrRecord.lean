module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrChallenge

@[expose] public section
/-! Install the scalar getter with the returned six extension coefficients. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustCalls (Value)
open HayateRustUllbcHeap (Datum Heap)
open HayateRustUllbcCall (Reply Request)
open HayateRustUllbcEffects (Change)
open HayateDesign (Setup)
open InputIndexedOracle (World)
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 64000
namespace MachineCode.Blocks.Fresh
open Erasure (Base State)
open Logged (Router)
open Loop.Wiring.Prelude (Radix Other)
open Cells (Output Choice)
variable {α S T : Type} {i j k d : Nat} {keep : List Nat} {b : Bool}
    {lib : Imports S} {mem : Heap} {req : Request} {xs : List Datum}
    {ans : Reply} {ch : Change} {it : DigestIter} {f : PureFn}
    {radix : Radix} {other : Other} {s : LinkServices α T}
    {machine : Imports (State α T)} {x y : Base T}
    {device : Imports (Base T)} {table : Router α T}
    {obj : Setup → Bool → Value α} {setup : Setup} {w : World}
open HayateFlow (Cursor)
open HayateRustTokens (Token)
open Wire (Bytes)
open NativeTranscript (utf8)
open HayateRustGkr (sourceName)
variable {tag : Erasure.Note α} {state : T} {initial stop₀ : Cursor}
    {ts : List Token} {logs : List Bytes} {out : Output i j mem req} {rule : ActionRule}
    {ad : StatementAdapters} {r : RosterMethods} {reader : PortReader α} {checker : PureFn}
    {test : Reply → Prop} {method : CostMethod} {a : ServiceAction α T i j mem req}
variable {schedule : InitialSchedule} {writer₀ : HeaderWriter}
open Erasure (written)
open Logged (Script Op)
open HayateRustUllbcHeap renaming Address → Addr
open HayateTypedInput (typed marker)
variable {D : Type} {v : D} {label : Bytes} {width n : Nat}
    {start stop : State α T} {respond : List Nat → D}
open HayateRustUllbcHashState (message encode)
open HayateRustUllbcRelocate (value push pop map_eq)
open Loop.Wiring.Prelude (okValue)
variable {compute : PairMethod} {test₀ : DigitTest} {dims : Dimensions}
    {bytes₀ : Option Bytes} {tr ptr tablePtr : Addr} {words : List Datum}
variable {solo : Bool} {data₀ : Option Bytes} {ordinary : Cells.deferred i j = false}
    {hit : reference (siteHooks i j) ≠ none} {rule₀ : serviceRule i j = .binding label}
variable {build : SwitchBuilders}
variable {checks : EndChecks} {shape : ShapeBuilder}
    {put : Datum → Option Bytes} {values₀ : List Datum} {num : Nat}
variable {batch : ShapeOperations}
variable {general : serviceRule i j = .general}
open HayateLeaves (Sextic)
def coinArgs (mem : Heap) : List Datum → Option Bytes
  | [_,.pointer addr (some len)] => message mem addr len
  | _ => none

def drawnCell (ns : List Nat) := sexticCell (HayateRustChannel.reply ns)

def coinRecord : ImportRecord := fun m q ans ts =>
  ∃ label ns, coinArgs m q.values = some label ∧ ans = ⟨drawnCell ns,[]⟩ ∧
    ts = Feedback.coin label ns

def coinAt (ordinary : Cells.deferred i j = false) (hit : reference (siteHooks i j) ≠ none)
    (general : serviceRule i j = .general) (x : Base T) (mem : Heap) (req : Request) :
    ServiceAction α T i j mem req :=
  match coinArgs mem req.values with
  | none => .reject
  | some label =>
    .call ordinary hit (general.symm ▸ ActionBody.interactive
      (coinScript label fun ns => (.pure (drawnCell ns),x.2)))

theorem records_coin :
    RecordsMethod obj setup w x (coinRecord mem req)
      ((coinAt (α := α) ordinary hit general x mem req).asChoice.method x) := by
  intro ans y tag ret
  rw [coinAt] at ret
  split at ret
  · simp only [ServiceAction.asChoice,Choice.method] at ret
    cases ret
  rename_i lab read
  let body := coinScript lab fun ns =>
    (Output.pure (i := i) (j := j) (mem := mem) (req := req) (drawnCell ns),x.2)
  have eq {r₀ : ActionRule} (h : r₀ = .general) :
      (h.symm ▸ ActionBody.interactive body : ActionBody (Output i j mem req × T) r₀).program =
        body := by subst r₀; rfl
  rw [ServiceAction.asChoice,eq general] at ret
  change Logged.Method.Responds obj setup w x
    (.script (coinScript lab fun ns =>
      (⟨drawnCell ns,[]⟩,x.2))) ans y tag at ret
  cases ret with
  | script run =>
    obtain ⟨ns,out,rfl⟩ := coin_returns run
    exact ⟨_,_,rfl,lab,ns,read,(Prod.mk.inj out).1,rfl⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
