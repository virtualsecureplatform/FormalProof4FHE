module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshKeySingleEntry

@[expose] public section
/-! Check the final writes of a helper script while preserving all lawful replies and their exact event traces. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustCalls (Call)
open HayateRustMir (Tick SiteRef)
open HayateRustUllbcHeap (Datum Heap)
open HayateRustUllbcCall (Reply)
open HayateRustEntry (Entry)
open HayateRustAccepted (Surface)
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 30000

namespace MachineCode.Blocks.Fresh
variable {α S : Type} {i j n k l dst fuel depth : Nat} {a : Call α}
    {lib : Imports S} {pick : Decode α S} {entry : Input α S} {s : Surface}
    {x y : S} {mem post first after : Heap} {xs : List Datum} {ans : Reply}
    {p : Passage S} {ps : List (Passage S)} {v : Entry}
open Parents (Before)
open Loop (Incoming uniqueFrom)
open Loop.Wiring.Prelude (Transition)
variable {back : Incoming}
open HayateRustUllbc (BasicBlock)
open HayateRustUllbcExit (readBits)
open HayateRustUllbcHeap renaming Address → Addr
open Loop.Wiring.Prelude (Walk)
open Parents (batchPrior walk_kept Foreign)
open Loop.Wiring (Kept Outer)
variable {slot ty yes : Nat}
open Parents (Front atCell Seed)
open HayateRustUllbcRelocate (value push)
variable {packet ident : Datum} {idx : Nat}
open Loop.Wiring (Wired)
open HayateRustUllbcCall (Request)
variable {ptr : Addr} {req : Request}
open Cells (Services Choice)
open Erasure (State Base instrument)
open HayateRustCalls (Value)
open HayateDesign (Setup)
open InputIndexedOracle (World)
open Loop.Wiring.Prelude (Radix Other)
variable {T : Type} {obj : Setup → Bool → Value α} {setup : Setup} {w : World}
    {device : Imports (Base T)} {svc : Services α T}
    {radix : Radix} {other : Other} {start stop : State α T}
variable {note : Erasure.Annotation α T} {func : PureFn}
open HayateRustVerifiers (role)
open Loop (overwrite)
open Loop.Wiring.Prelude (observedSlot)
variable {b : Bool} {last mid : Heap}
variable {site : BatchSite} {refs : List Datum} {output err : Datum}
variable {ad : StatementAdapters}
variable {caller : Logged.Router α T} {d fn : Nat} {pc₀ : Passage S} {ev : Receipt}
    {f : PureFn} {r : RosterMethods} {read : PortReader α}
open Loop Loop.Wiring Loop.Wiring.Prelude
variable {methods₀ : Nat → Nat → Option PureFn} {checker : PureFn}
open Cells (Output)
open HayateFlow (Cursor)
open HayateRustTokens (Token)
open Wire (Bytes)
variable {u v₀ : Base T} {tag : Erasure.Note α} {state : T} {initial stop₀ : Cursor}
  {ts : List Token} {logs : List Bytes} {out : Output i j mem req}
def permittedWrites (i : Nat) (mem : Heap) (req : Request) (ans : Reply) :=
  ans.changes.all (allowedWrite (inKey i) (reserved i) mem req.values)

def checkOutput (result : Output i j mem req) : Output i j mem req :=
  if permittedWrites i mem req result.answer then result else .pure .vacant

def checkProgram : Cells.Program T i j mem req → Cells.Program T i j mem req
  | .done (r,state) => .done (checkOutput r,state)
  | .step op next => .step op fun y => checkProgram (next y)

theorem check_output (r : Output i j mem req) :
    permittedWrites i mem req (checkOutput r).answer = true := by
  unfold checkOutput
  split
  · assumption
  rfl

theorem checked_writes (p : Cells.Program T i j mem req)
    (run : (checkProgram p).erase.Returns w initial (ans,state) stop₀ ts logs) :
    permittedWrites i mem req ans = true := by
  induction p generalizing initial stop₀ ts logs with
  | done x =>
    obtain ⟨r,state⟩ := x
    rw [checkProgram,Cells.Program.erase] at run
    cases run
    exact check_output r
  | step op next ih =>
    rw [checkProgram,Cells.Program.erase] at run
    cases run with
    | step _ _ _ _ rest => exact ih _ rest

theorem preserve_program (p : Cells.Program T i j mem req)
    (ok : permittedWrites i mem req ans = true)
    (run : p.erase.Returns w initial (ans,state) stop₀ ts logs) :
    (checkProgram p).erase.Returns w initial (ans,state) stop₀ ts logs := by
  induction p generalizing initial stop₀ ts logs with
  | done x =>
    obtain ⟨r,state⟩ := x
    rw [Cells.Program.erase] at run
    cases run
    rw [checkProgram,Cells.Program.erase,checkOutput,ite_eq_left ok]
    constructor
  | step op next ih =>
    rw [Cells.Program.erase] at run
    rw [checkProgram,Cells.Program.erase]
    cases run with
    | step a b c d rest => exact .step a b c d (ih _ rest)

theorem original_program (p : Cells.Program T i j mem req)
    (live : ans.value.present = some ans.value)
    (run : (checkProgram p).erase.Returns w initial (ans,state) stop₀ ts logs) :
    p.erase.Returns w initial (ans,state) stop₀ ts logs := by
  induction p generalizing initial stop₀ ts logs with
  | done x =>
    obtain ⟨r,state⟩ := x
    rw [checkProgram,Cells.Program.erase,checkOutput] at run
    split at run
    · exact run
    cases run
    contradiction
  | step op next ih =>
    rw [checkProgram,Cells.Program.erase] at run
    rw [Cells.Program.erase]
    cases run with
    | step a b c d rest => exact .step a b c d (ih _ rest)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
