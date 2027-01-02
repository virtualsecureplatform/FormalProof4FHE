module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshRowRouter

@[expose] public section
/-! Obtain packet protection and the exact slice operation from installed services. -/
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
theorem row_base (active : i ∈ rowFrames) : baseSite ad r checker i j = true := by
  simp only [rowFrames,List.mem_cons,List.not_mem_nil,or_false] at active
  rcases active with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem row_select (live : j ∈ rowPrior i) :
    (linkTable radix other ad r read checker s.rows).select i j x mem req =
      (rowAction (s.base.select i j x mem req)).asChoice.method x := by
  have ⟨early,otherSite⟩ := row_disjoint live
  rw [link_select (row_base (row_frames live)),LinkServices.ordinary (row_frames live) early]
  simp only [LinkServices.rows,otherSite,Bool.false_eq_true,ite_false,
    List.contains_iff_mem.mpr live,ite_true]

theorem LinkServices.row_storage
    (ok : (linkTable radix other ad r read checker s.rows).Handles obj setup w device) :
    RowStorage (monitored (linkTable radix other ad r read checker s.rows) obj setup w device) := by
  refine ⟨ok.cleanup,?_,?_⟩
  · intro i j live x m q ans y _ run
    obtain ⟨⟨out,next⟩,executed,eq⟩ := Option.map_eq_some_iff.mp run
    cases eq
    obtain ⟨tag,resp⟩ := ok.response _ _ _ _ _ _ _ executed
    rw [row_select live] at resp
    have held := row_action _ resp
    exact List.all_eq_true.mpr fun _ h =>
      (Bool.and_eq_true_iff.mp (List.all_eq_true.mp held _ h)).1
  intro v
  refine read_only_method ok ?_
  intro x m q
  have active : algebraFor v ∈ rowFrames := by cases v <;> decide
  rw [link_select (row_base active),LinkServices.ordinary active (by decide)]
  have hit : rowSlice (algebraFor v) 86 = true := by cases v <;> rfl
  simp only [LinkServices.rows,hit,ite_true]
  exact deref_rows (by cases v <;> rfl)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
