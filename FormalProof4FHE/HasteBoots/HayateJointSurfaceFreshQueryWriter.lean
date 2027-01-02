module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshQueryRead

@[expose] public section
/-! Interpret the exact digit append operations without allowing the transcript service to replace the query. -/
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
def digitLabel (solo : Bool) :=
  if solo then utf8 "canonical key-switch virtual input digit evals v16"
  else utf8 "HasteBoots fused Role-2 virtual input digit evals v16"

def digitFields (solo : Bool) (m : Heap) : List Datum → Option Bytes
  | [_,.pointer p (some n),arg] => do
    let label ← message m p n
    if label = digitLabel solo then
      let row := wireVec (wireVec wireRaw)
      (if solo then row else wireVec row) (← borrowOne m arg)
    else none
  | _ => none

def digitRecord (solo : Bool) : ImportRecord := fun m q ans ops =>
  ans = ⟨.tuple [],[]⟩ ∧ CountsAs (digitLabel solo) (digitFields solo m q.values) ops

def digitWrite (solo : Bool) (x : Base T) (m : Heap) (q : Request)
    (ordinary : Cells.deferred i j = false) (hit : reference (siteHooks i j) ≠ none)
    (writer : serviceRule i j = .binding (digitLabel solo)) : ServiceAction α T i j m q :=
  writeAction ordinary hit writer (digitFields solo m q.values) (fun _ => (.pure (.tuple []),x.2))

theorem digit_written
    (writer : serviceRule i j = .binding (digitLabel solo)) :
    RecordsMethod obj setup w x (digitRecord solo mem req)
      ((checkChoice (α := α) (digitWrite solo x mem req ordinary hit writer).asChoice).method x) := by
  intro ans y tag ret
  rw [digitWrite] at ret
  cases eq : digitFields solo mem req.values with
  | none =>
    rw [eq] at ret
    change Logged.Method.Responds obj setup w x .reject ans y tag at ret
    cases ret
  | some data₀ =>
    have shape {r₀ : ActionRule} (h : r₀ = .binding (digitLabel solo)) :
        (h.symm ▸ ActionBody.write data₀ (fun _ => (.pure (.tuple []),x.2)) :
          ActionBody (Output i j mem req × T) r₀).program =
        .step (.append (digitLabel solo) data₀) (fun _ => .done (.pure (.tuple []),x.2)) := by
      subst r₀
      rfl
    rw [eq,writeAction,ServiceAction.asChoice,shape writer] at ret
    change Logged.Method.Responds obj setup w x
      (.script (.step (.append (digitLabel solo) data₀) fun _ => .done (⟨.tuple [],[]⟩,x.2))) ans y tag at ret
    cases ret with
    | script run =>
      obtain ⟨u,_,_,_,_,same,ev,rfl,rest⟩ := returned_step run
      have sent : u = .append (digitLabel solo) data₀ := FixedToken.unique (.message _ _) same.symm ev
      subst u
      cases rest
      exact ⟨_,_,rfl,rfl,_,eq,rfl⟩

theorem digit_write_unit (read : Records machine i j (digitRecord solo)) :
    ReadOnlyAt machine i j (fun _ _ => some (.tuple [])) := by
  intro _ _ _ _ _ sent
  obtain ⟨_,⟨rfl,_⟩,_⟩ := read _ _ _ _ _ sent
  exact ⟨rfl,rfl⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
