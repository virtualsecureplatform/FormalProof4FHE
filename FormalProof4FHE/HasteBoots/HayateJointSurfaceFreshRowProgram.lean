module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshRowLate

@[expose] public section
/-! Guard each possible reply and preserve every legal adaptive response. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

open HayateRustCalls (Call Value Target)
open HayateRustMir (events Tick SiteRef)
open HayateRustUllbcHeap (Datum Heap)
open HayateRustUllbcCall (Reply)
open HayateRustFlow (Follows Event Plan Stage)
open HayateRustRun (Line Across Effects)
open HayateDesign (Setup)
open InputIndexedOracle (World)
open HayateRustTokens (Token)

noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 30000

namespace MachineCode.Blocks.Fresh
open Erasure (Base State watch written)
open Logged (Router)
variable {α T : Type} {i j n k l fuel depth : Nat} {a c : Call α}
    {obj : Setup → Bool → Value α} {setup : Setup} {w : World}
    {device : Imports (Base T)} {table : Router α T} {start stop mid : State α T}
    {target : Target} {name : String} {em : Emission α (Base T)}
    {es : List (Line α (State α T))} {q : Line α (State α T)}
    {machine : Imports (State α T)} {us vs : List Token}
variable {point : Decode α (State α T)} {input : Input α (State α T)}
    {path : List (Passage (State α T))} {p : Passage (State α T)} {ref : SiteRef}
    {mem post : Heap} {xs : List Datum} {ans : Reply} {ev : Receipt}
open HayateRustSeries (flatten)
open HayateRustCalls (Site Expr)
open HayateLocations (Version)
open NativeTranscript (utf8)
open Wire (Bytes)
open HayateRustGkr (multiplicities expanded childName childContext sourceName)
open HayateRustUllbcCall (Request)
open HayateRustEntry (Entry)
open Cells (Choice Services)
open Loop Loop.Wiring Loop.Wiring.Prelude
variable {ad : StatementAdapters} {r : RosterMethods} {read : PortReader α} {checker : PureFn}
    {radix : Radix} {other : Other} {svc : Services α T} {s : LinkServices α T}
    {req : Request} {x : Base T}
open Cells (Output)
open HayateFlow (Cursor)
variable {u v₀ : Base T} {tag : Erasure.Note α} {state : T} {initial stop₀ : Cursor}
    {ts : List Token} {logs : List Bytes} {out : Output i j mem req} {rule : ActionRule}
/-- Shared inputs remain readable across the lookup wrappers. Preserve the
    allocation behind each borrow as well as its local reference. -/
def sharedRoots : Nat → List Nat
  | 13 | 15 => [4]
  | 14 | 16 => [3]
  | 23 => [2,5,3]
  | 24 => [2,5]
  | _ => []

def sharedSlots : Nat → List Nat
  | 13 => [1,4,53,81,82,83]
  | 15 => [1,4,43,69,70,71]
  -- Stacked lookup geometry remains live until split_point and scalar_query.
  | 14 => [1,3,4,5,34,38,40,65,140,142,143,145,178,179]
  | 16 => [1,3,4,32,35,37,39,114,116,117,119,152,153]
  | i => rowSlots i

/-- Rotation receives an array of two borrowed slices. Switching receives
    just one slice. Follow their pointers to protect the vectors themselves. -/
def pairWatch (part : Nat) (m : Heap) : Option HayateRustUllbcHeap.Root := do
  let .array refs := m (.localSlot 5) | none
  let ref ← refs[part]?
  ref.target.bind HayateRustUllbcEffects.base

def digitWatches : Nat → List (Heap → Option HayateRustUllbcHeap.Root)
  | 13 => [pairWatch 0, pairWatch 1]
  | 15 => [pointerWatch 5]
  | _ => []

def withinRows (i : Nat) (mem : Heap) (req : Request) (ans : Reply) :=
  ans.changes.all fun c =>
    rowWrite (rowSlots i) (rowSlot i) mem req.values c &&
    ((sharedRoots i).all (fun d => rowWrite (sharedSlots i) d mem req.values c) &&
     (digitWatches i).all (fun f => cellWrite [1,5] f mem req.values c))

def rowOutput (result : Output i j mem req) : Output i j mem req :=
  if withinRows i mem req result.answer then result else .pure .vacant

def rowProgram : Cells.Program T i j mem req → Cells.Program T i j mem req
  | .done (r,state) => .done (rowOutput r,state)
  | .step op next => .step op fun y => rowProgram (next y)

theorem row_output (r : Output i j mem req) :
    withinRows i mem req (rowOutput r).answer = true := by
  unfold rowOutput
  split
  · assumption
  rfl

theorem row_writes (p : Cells.Program T i j mem req)
    (run : (rowProgram p).erase.Returns w initial (ans,state) stop₀ ts logs) :
    withinRows i mem req ans = true := by
  induction p generalizing initial stop₀ ts logs with
  | done x =>
    obtain ⟨r,state⟩ := x
    rw [rowProgram,Cells.Program.erase] at run
    cases run
    exact row_output r
  | step op next ih =>
    rw [rowProgram,Cells.Program.erase] at run
    cases run with
    | step _ _ _ _ rest => exact ih _ rest

theorem preserve_row_program (p : Cells.Program T i j mem req)
    (ok : withinRows i mem req ans = true)
    (run : p.erase.Returns w initial (ans,state) stop₀ ts logs) :
    (rowProgram p).erase.Returns w initial (ans,state) stop₀ ts logs := by
  induction p generalizing initial stop₀ ts logs with
  | done x =>
    obtain ⟨r,state⟩ := x
    rw [Cells.Program.erase] at run
    cases run
    rw [rowProgram,Cells.Program.erase,rowOutput,ite_eq_left ok]
    constructor
  | step op next ih =>
    rw [Cells.Program.erase] at run
    rw [rowProgram,Cells.Program.erase]
    cases run with
    | step a b c d rest => exact .step a b c d (ih _ rest)

theorem original_row_program (p : Cells.Program T i j mem req)
    (live : ans.value.present = some ans.value)
    (run : (rowProgram p).erase.Returns w initial (ans,state) stop₀ ts logs) :
    p.erase.Returns w initial (ans,state) stop₀ ts logs := by
  induction p generalizing initial stop₀ ts logs with
  | done x =>
    obtain ⟨r,state⟩ := x
    rw [rowProgram,Cells.Program.erase,rowOutput] at run
    split at run
    · exact run
    cases run
    contradiction
  | step op next ih =>
    rw [rowProgram,Cells.Program.erase] at run
    rw [Cells.Program.erase]
    cases run with
    | step a b c d rest => exact .step a b c d (ih _ rest)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
