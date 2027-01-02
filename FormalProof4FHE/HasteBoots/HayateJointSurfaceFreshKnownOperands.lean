module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshPointFrame

@[expose] public section
/-! Interpret the public input transcript operands and the two geometry reads in virtual_public_input_query. -/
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
def knownMessage := utf8 "canonical key-switch virtual known input v16"
def knownChallenge := utf8 "canonical key-switch virtual input challenges v16"

def profileReader (slot : Nat) : PureFn := fun mem args =>
  match args with
  | [.pointer p none] => (geometryWord p slot).load mem
  | _ => none

def tableWords (a : Addr) := a.field (.adt 581 none) 2

def pointValues : PureFn := fun mem args =>
  match args with
  | [.pointer a none] => do
    let .vector xs ← (tableWords a).load mem | none
    return .pointer (tableWords a) (some xs.length)
  | _ => none

def copyValues : PureFn := fun mem args =>
  match args with
  | [p] => readVector mem p
  | _ => none

/-- This projected backend uses the identity default for normalize_values. -/
def projectedValues : PureFn := fun _ args =>
  match args with
  | [_,.vector xs] => some (.vector xs)
  | _ => none

def knownFields (m : Heap) : List Datum → Option Bytes
  | [_,.pointer p (some n),arg] => do
    let label ← message m p n
    if label = knownMessage then
      let .tuple [digest,values] ← borrowOne m arg | none
      return (← wireStamp digest) ++ (← wireVec wireRaw values)
    else none
  | _ => none

def knownWrite (x : Base T) (m : Heap) (q : Request) : ServiceAction α T 59 14 m q :=
  writeAction (label := knownMessage) rfl (by decide +kernel) rfl
    (knownFields m q.values) (fun _ => (.pure (.tuple []),x.2))

def knownRecord : ImportRecord := fun m q ans ops =>
  ans = ⟨.tuple [],[]⟩ ∧ CountsAs knownMessage (knownFields m q.values) ops

theorem records_known :
    RecordsMethod obj setup w x (knownRecord mem req)
      ((knownWrite (α := α) x mem req).asChoice.method x) := by
  intro ans y tag ret
  rw [knownWrite] at ret
  cases eq : knownFields mem req.values with
  | none =>
    rw [eq] at ret
    change Logged.Method.Responds obj setup w x .reject ans y tag at ret
    cases ret
  | some data₀ =>
    rw [eq] at ret
    change Logged.Method.Responds obj setup w x
      (.script (.step (.append knownMessage data₀) fun _ => .done (⟨.tuple [],[]⟩,x.2))) ans y tag at ret
    cases ret with
    | script run =>
      obtain ⟨u,_,_,_,_,same,ev,rfl,rest⟩ := returned_step run
      have hit : u = .append knownMessage data₀ := FixedToken.unique (.message _ _) same.symm ev
      subst u
      cases rest
      exact ⟨_,_,rfl,rfl,_,eq,rfl⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
