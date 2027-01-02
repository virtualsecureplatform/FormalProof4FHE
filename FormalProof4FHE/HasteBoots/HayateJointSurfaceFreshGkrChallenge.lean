module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshDirectHandlers

@[expose] public section
/-! Match the logged extension-field request and all three type frames. -/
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
def sexticCell (x : Sextic) := Datum.data 7 none [.array ((List.ofFn x).map linkCell)]

def coinScript (label : Bytes) (respond : List Nat → D) : Script D :=
  .step (Logged.request (Feedback.note (typed false))) fun _ =>
  .step (Logged.request (Feedback.note (HayateTypedInput.marker true))) fun _ =>
  .step (Logged.request (Feedback.note HayateTypedInput.basis)) fun _ =>
  .step (.field label 6) fun r =>
  .done (respond (match r.token with | .field _ _ ns => ns | _ => []))

theorem coin_returns (run : (coinScript label respond).Returns w initial v stop₀ ts logs) :
    ∃ ns, v = respond ns ∧ ts = Feedback.coin label ns := by
  obtain ⟨t,_,_,_,_,same,ev,rfl,first⟩ := returned_step run
  have et : t = Feedback.note (typed false) := FixedToken.unique (.message _ _) same.symm ev
  subst t
  obtain ⟨u,_,_,_,_,same,ev,rfl,second⟩ := returned_step first
  have eu : u = Feedback.note (HayateTypedInput.marker true) :=
    FixedToken.unique (.message _ _) same.symm ev
  subst u
  obtain ⟨z,_,_,_,_,same,ev,rfl,third⟩ := returned_step second
  have ez : z = Feedback.note HayateTypedInput.basis :=
    FixedToken.unique (.message _ _) same.symm ev
  subst z
  obtain ⟨t,_,_,_,_,same,ev,rfl,rest⟩ := returned_step third
  cases ev <;> simp only [Logged.request, Op.field.injEq] at same <;> try contradiction
  obtain ⟨rfl,rfl⟩ := same
  cases rest
  exact ⟨_,rfl,rfl⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
