module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshZeroVisit

@[expose] public section
/-! Read the argument of a shape method and encode its validation result with the Rust tags. -/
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
structure ShapeOperations where
  validate : Datum → Option (Option Nat)
  reduced : Datum → Option Datum
  encode : Datum → Option Bytes

def inspectShared (read : Datum → Option Datum) : PureFn := fun mem xs => do
  let [p] := xs | none
  read (← borrowOne mem p)

def degreeReply : Option Nat → Datum
  | some d => okValue 491 (.bits d)
  | none => .data 491 (some 1) [.data 204 (some 0) [.data 359 (some 0) []]]

def ShapeOperations.degree (f : ShapeOperations) : PureFn :=
  inspectShared fun sh => (f.validate sh).map degreeReply

def ShapeOperations.lower (f : ShapeOperations) : PureFn := inspectShared f.reduced

def shapeLabel := utf8 "packed zerocheck v1"
def reducedLabel := utf8 "packed sumcheck v1"
def expectedLabel := utf8 "packed claimed sum"

def borrowedBytes (put : Datum → Option Bytes) (label : Bytes) (m : Heap) :
    List Datum → Option Bytes
  | [_,.pointer p (some n),arg] => do
    let name ← message m p n
    if name = label then put (← borrowOne m arg) else none
  | _ => none

def appendRead (label : Bytes) (read : Heap → List Datum → Option Bytes) : ImportRecord :=
  fun m q ans ops => ans = ⟨.tuple [],[]⟩ ∧ CountsAs label (read m q.values) ops

def appendFrom (ordinary : Cells.deferred i j = false) (marked : reference (siteHooks i j) ≠ none)
    (rule : serviceRule i j = .binding label) (read : Heap → List Datum → Option Bytes)
    (x : Base T) (m : Heap) (q : Request) : ServiceAction α T i j m q :=
  writeAction ordinary marked rule (read m q.values) (fun _ => (.pure (.tuple []),x.2))

theorem records_append (read : Heap → List Datum → Option Bytes) :
    RecordsMethod obj setup w x (appendRead label read mem req)
      ((appendFrom (α := α) ordinary hit rule₀ read x mem req).asChoice.method x) := by
  intro ans y tag ret
  rw [appendFrom] at ret
  cases eq : read mem req.values with
  | none =>
    rw [eq] at ret
    change Logged.Method.Responds obj setup w x .reject ans y tag at ret
    cases ret
  | some data₀ =>
    have shape {r₀ : ActionRule} (h : r₀ = .binding label) :
        (h.symm ▸ ActionBody.write data₀ (fun _ => (.pure (.tuple []),x.2)) :
          ActionBody (Output i j mem req × T) r₀).program =
        .step (.append label data₀) (fun _ => .done (.pure (.tuple []),x.2)) := by
      subst r₀
      rfl
    rw [eq,writeAction,ServiceAction.asChoice,shape rule₀] at ret
    change Logged.Method.Responds obj setup w x
      (.script (.step (.append label data₀) fun _ => .done (⟨.tuple [],[]⟩,x.2))) ans y tag at ret
    cases ret with
    | script run =>
      obtain ⟨u,_,_,_,_,same,ev,rfl,rest⟩ := returned_step run
      have h : u = .append label data₀ := FixedToken.unique (.message _ _) same.symm ev
      subst u
      cases rest
      exact ⟨_,_,rfl,rfl,_,eq,rfl⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
