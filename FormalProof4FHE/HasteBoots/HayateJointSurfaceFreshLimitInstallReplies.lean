module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLimitInstallMethods

@[expose] public section
/-! Propagate a reply invariant through every adaptive transcript branch and the row guard. -/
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

def RepliesMeet (test : Reply → Prop) : Cells.Program T i j mem req → Prop
  | .done r => test r.1.answer
  | .step _ next => ∀ v, RepliesMeet test (next v)

def ServiceAction.meets (test : Reply → Prop) : ServiceAction α T i j mem req → Prop
  | .reject => True
  | .silent _ r => test r.answer
  | .call _ _ body => RepliesMeet test body.program
  | .port .. => False

theorem RepliesMeet.result {p : Cells.Program T i j mem req} (good : RepliesMeet test p)
    (run : p.erase.Returns w initial (ans,state) stop₀ ts logs) : test ans := by
  induction p generalizing initial stop₀ ts logs with
  | done x =>
    obtain ⟨r,state⟩ := x
    rw [Cells.Program.erase] at run
    cases run
    exact good
  | step op next ih =>
    rw [Cells.Program.erase] at run
    rw [RepliesMeet] at good
    cases run with
    | step _ _ _ _ rest => exact ih _ (good _) rest

theorem ServiceAction.meets.result (good : a.meets test)
    (reply : (a.asChoice.method x).Responds obj setup w x ans y tag) : test ans := by
  cases a with
  | silent _ r =>
    rw [asChoice] at reply
    rw [(reply.unique Logged.Method.pure).1]
    exact good
  | call _ _ body =>
    rw [asChoice,Choice.method] at reply
    cases reply with
    | script run => exact RepliesMeet.result (p := body.program) good run
  | reject => cases reply
  | port => exact False.elim good

theorem row_checked (good : test out.answer) (nil : test ⟨.vacant,[]⟩) :
    test (rowOutput out).answer := by
  rw [rowOutput]
  split
  · exact good
  exact nil

theorem RepliesMeet.rows {p : Cells.Program T i j mem req} (good : RepliesMeet test p)
    (nil : test ⟨.vacant,[]⟩) : RepliesMeet test (rowProgram p) := by
  induction p with
  | done x =>
    obtain ⟨r,state⟩ := x
    rw [rowProgram,RepliesMeet]
    exact row_checked good nil
  | step op next ih =>
    rw [rowProgram,RepliesMeet]
    rw [RepliesMeet] at good
    exact fun v => ih v (good v)

theorem ServiceAction.meets.rows (good : a.meets test) (nil : test ⟨.vacant,[]⟩) :
    (rowAction a).meets test := by
  cases a with
  | silent _ r => exact row_checked (out := r) good nil
  | call _ _ body =>
    rw [rowAction,meets,row_body]
    exact RepliesMeet.rows good nil
  | _ => exact trivial


end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
