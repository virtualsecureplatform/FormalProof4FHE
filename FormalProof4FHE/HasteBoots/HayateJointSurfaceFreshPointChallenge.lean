module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshPointRecord
public import FormalProof4FHE.HasteBoots.HayateRustUllbcHashState

@[expose] public section
/-! Read the label from the actual Rust byte slice and return the matching Goldilocks vector. -/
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
open HayateRustUllbcHashState (message message_iff encode)
open Erasure (project after)

def primeArgs (mem : Heap) : List Datum → Option (Bytes × Nat)
  | [_,.pointer addr (some len),.bits width] =>
    (message mem addr len).map fun label => (label,width)
  | _ => none

def primeCells (ns : List Nat) := ns.map (linkCell ∘ HayateRustPrime.gold)

def drawAt (x : Base T) (mem : Heap) (req : Request) : ServiceAction α T 51 4 mem req :=
  match primeArgs mem req.values with
  | none => .reject
  | some (label,width) =>
    .call rfl (by decide +kernel) (.interactive (primeScript label width fun ns =>
      (.pure (.vector (primeCells ns)),x.2)))

def primeRecord : ImportRecord := fun m q ans ts =>
  ∃ label width ns, primeArgs m q.values = some (label,width) ∧
    ans = ⟨.vector (primeCells ns),[]⟩ ∧ ts = Feedback.prime label width ns ∧
    ns.length = width ∧ width ≤ 548

theorem records_draw :
    RecordsMethod obj setup w x (primeRecord mem req)
      ((drawAt (α := α) x mem req).asChoice.method x) := by
  intro ans y tag ret
  rw [drawAt] at ret
  split at ret
  · simp only [ServiceAction.asChoice,Choice.method] at ret
    cases ret
  rename_i lab num read
  change Logged.Method.Responds obj setup w x
    (.script (primeScript lab num fun ns =>
      (⟨.vector (primeCells ns),[]⟩,x.2))) ans y tag at ret
  cases ret with
  | script run =>
    obtain ⟨ns,eq,rfl,len,bound⟩ := prime_returns run
    exact ⟨_,_,rfl,lab,num,ns,read,(Prod.mk.inj eq).1,rfl,len,bound⟩

theorem prime_args {arg : Datum} {ptr : Addr}
    (read : ptr.load mem = some (.array (encode label))) :
    primeArgs mem [arg,.pointer ptr (some label.length),.bits width] = some (label,width) := by
  have raw : message mem ptr label.length = some label := by
    apply message_iff.mpr
    simp [Addr.load,read,Datum.elements,encode]
  rw [primeArgs,raw]
  rfl

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
