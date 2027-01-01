module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshRowAction

@[expose] public section
/-! Select the real vector dereference before child_mult and protect its incoming argument. -/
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
def derefRows (i j : Nat) (mem : Heap) (req : Request) : ServiceAction α T i j mem req :=
  if valid : Cells.deferred i j = false then
    match derefVec mem req.values with
    | some d => .silent valid (.pure d)
    | none => .reject
  else .reject

theorem deref_rows (ordinary : Cells.deferred i j = false) :
    (derefRows (α := α) (T := T) i j mem req).asChoice.method x =
      Loop.StdLib.method x ((derefVec mem req.values).map (fun d => ⟨d,[]⟩)) := by
  rw [derefRows,dite_eq_left ordinary]
  cases derefVec mem req.values <;> rfl

def rowSlice (i j : Nat) := (i == 23 || i == 24) && j == 86

def LinkServices.rows (s : LinkServices α T) : LinkServices α T :=
  let pick : SiteServices α T := { s.base with
    select := fun i j x m q =>
      if rowSlice i j then derefRows i j m q
      else if (rowPrior i).contains j then rowAction (s.base.select i j x m q)
      else s.base.select i j x m q }
  { s with base := pick }

theorem LinkServices.ordinary (active : i ∈ rowFrames) (early : j ≠ 221) :
    s.select i j x mem req = s.base.select i j x mem req := by
  simp only [rowFrames,List.mem_cons,List.not_mem_nil,or_false] at active
  rcases active with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rw [LinkServices.select] <;> simp [early]

theorem row_frames (inZone : j ∈ rowPrior i) : i ∈ rowFrames := by
  unfold rowPrior at inZone
  split at inZone <;> first | decide | contradiction

theorem row_disjoint (inZone : j ∈ rowPrior i) :
    j ≠ 221 ∧ rowSlice i j = false := by
  have active := row_frames inZone
  have ok : (rowPrior i).all (fun j => j != 221 && !rowSlice i j) = true := by
    simp only [rowFrames,List.mem_cons,List.not_mem_nil,or_false] at active
    rcases active with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  simpa only [Bool.and_eq_true,bne_iff_ne,Bool.not_eq_true'] using
    List.all_eq_true.mp ok j inZone

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
