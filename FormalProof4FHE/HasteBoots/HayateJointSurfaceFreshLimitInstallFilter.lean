module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLimitInstallReplies

@[expose] public section
/-! Filter the last reply of each script without changing any of its transcript operations. -/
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

def costOutput (r : Output i j mem req) : Output i j mem req :=
  if costWrites i j mem req r.answer then r else .pure .vacant

def costPair (p : Output i j mem req × T) := (costOutput p.1,p.2)

def costProgram : Cells.Program T i j mem req → Cells.Program T i j mem req
  | .done p => .done (costPair p)
  | .step op next => .step op (fun k => costProgram (next k))

def costBody : {rule : ActionRule} →
    ActionBody (Output i j mem req × T) rule → ActionBody (Output i j mem req × T) rule
  | _, .pure r => .pure (costPair r)
  | _, .write d f => .write d (fun v => costPair (f v))
  | _, .hash addr f => .hash addr (fun v => costPair (f v))
  | _, .interactive p => .interactive (costProgram p)

def costFilter : ServiceAction α T i j mem req → ServiceAction α T i j mem req
  | .silent ordinary out => .silent ordinary (costOutput out)
  | .call ordinary hit body => .call ordinary hit (costBody body)
  | _ => .reject

def CostSafe (i j : Nat) (m : Heap) (q : Request) (ans : Reply) :=
  costWrites i j m q ans = true

theorem cost_output (out : Output i j mem req) :
    CostSafe i j mem req (costOutput out).answer := by
  rw [costOutput]
  split
  · assumption
  rfl

theorem cost_program (p : Cells.Program T i j mem req) :
    RepliesMeet (CostSafe i j mem req) (costProgram p) := by
  induction p with
  | done d => exact cost_output d.1
  | step op next ih => exact ih

theorem cost_body (body : ActionBody (Output i j mem req × T) rule) :
    (costBody body).program = costProgram body.program := by
  cases body <;> rfl

theorem cost_filter (a : ServiceAction α T i j mem req) :
    (costFilter a).meets (CostSafe i j mem req) := by
  cases a with
  | silent _ r => exact cost_output r
  | call _ _ body =>
    rw [costFilter,ServiceAction.meets,cost_body]
    exact cost_program _
  | _ => exact trivial

theorem cost_preserved (p : Cells.Program T i j mem req)
    (ok : CostSafe i j mem req ans)
    (run : p.erase.Returns w initial (ans,state) stop₀ ts logs) :
    (costProgram p).erase.Returns w initial (ans,state) stop₀ ts logs := by
  induction p generalizing initial stop₀ ts logs with
  | done x =>
    obtain ⟨r,state⟩ := x
    rw [Cells.Program.erase] at run
    cases run
    unfold CostSafe at ok
    simp only [costProgram,Cells.Program.erase,costPair,costOutput,ok,ite_true]
    constructor
  | step op next ih =>
    rw [Cells.Program.erase] at run
    rw [costProgram,Cells.Program.erase]
    cases run with
    | step a b c d rest => exact .step a b c d (ih _ rest)

theorem cost_original (p : Cells.Program T i j mem req)
    (live : ans.value.present = some ans.value)
    (run : (costProgram p).erase.Returns w initial (ans,state) stop₀ ts logs) :
    p.erase.Returns w initial (ans,state) stop₀ ts logs := by
  induction p generalizing initial stop₀ ts logs with
  | done x =>
    obtain ⟨r,state⟩ := x
    rw [costProgram,Cells.Program.erase,costPair,costOutput] at run
    split at run
    · exact run
    cases run
    contradiction
  | step op next ih =>
    rw [costProgram,Cells.Program.erase] at run
    rw [Cells.Program.erase]
    cases run with
    | step a b c d rest => exact .step a b c d (ih _ rest)


end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
