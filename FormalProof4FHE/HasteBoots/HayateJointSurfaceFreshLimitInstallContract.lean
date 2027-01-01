module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLimitInstallLinked

@[expose] public section
/-! Every response in the installed, instrumented verifier meets the stacked cost specification. -/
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

theorem LinkServices.cost_method (active : i ∈ costFrames) :
    ((s.costed radix).rows.select i j x mem req).meets
      ((costMethod radix i j).good i j mem req) := by
  by_cases endSite : i = 24 ∧ j = 221
  · obtain ⟨rfl,rfl⟩ := endSite
    exact cost_terminal
  rw [cost_service_base active (fun hi hj => endSite ⟨hi,hj⟩)]
  by_cases slice : rowSlice i j = true
  · obtain ⟨rfl,rfl⟩ := cost_slice active slice
    simp only [LinkServices.rows,slice,ite_true]
    exact cost_deref
  simp only [LinkServices.rows,slice,LinkServices.costed,dite_eq_left active]
  exact CostMethod.installed (method := costMethod radix i j)
    (ordinary := (cost_regular active).1) (inner := (cost_regular (j := j) active).2)
    (s.base.select i j x mem req)

theorem LinkServices.cost_contract
    (ok : (linkTable radix other ad r reader checker (s.costed radix).rows).Handles
      obj setup w device) :
    CostContract (monitored (linkTable radix other ad r reader checker (s.costed radix).rows)
      obj setup w device) radix := by
  intro i active j x m q ans y call
  obtain ⟨⟨out,next⟩,executed,eq⟩ := Option.map_eq_some_iff.mp call
  cases eq
  obtain ⟨tag,resp⟩ := ok.response _ _ _ _ _ _ _ executed
  rw [link_select (cost_base active)] at resp
  exact ServiceAction.meets.result (s.cost_method (radix := radix) active) resp


end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
