module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLimitInstallEdits

@[expose] public section
/-! Install only the ten counted frames and guard the continuation of the final source append. -/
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

def LinkServices.costed (s : LinkServices α T) (radix : Radix) : LinkServices α T :=
  let base : SiteServices α T := { s.base with
    select := fun i j x m q =>
      if active : i ∈ costFrames then
        let regular := cost_regular (j := j) active
        (costMethod radix i j).install regular.1 regular.2 (s.base.select i j x m q)
      else s.base.select i j x m q }
  ⟨base,fun i j x m q replies =>
    if i == 24 && j == 221 then costPair (s.respond i j x m q replies)
    else s.respond i j x m q replies⟩

theorem write_meets {label : Bytes} (ordinary : Cells.deferred i j = false)
    (seen : reference (siteHooks i j) ≠ none)
    (writer : serviceRule i j = .binding label) (payload : Option Bytes)
    (reply : LinkReply T i j mem req) (good : ∀ v, test (reply [v]).1.answer) :
    (writeAction (α := α) ordinary seen writer payload reply).meets test := by
  cases payload with
  | none => exact trivial
  | some d =>
    have fixed {rule : ActionRule} (h : rule = .binding label) :
        RepliesMeet test ((h.symm ▸ ActionBody.write d (fun v => reply [v]) :
          ActionBody (Output i j mem req × T) rule).program) := by
      subst rule
      exact good
    exact fixed writer

theorem cost_terminal :
    ((s.costed radix).rows.select 24 221 x mem req).meets
      ((costMethod radix 24 221).good 24 221 mem req) := by
  rw [LinkServices.select]
  change ServiceAction.meets (CostMethod.pass.good 24 221 mem req) _
  rw [pass_good]
  exact write_meets _ _ _ _ _ (fun _ => cost_output _)

theorem cost_service_base (active : i ∈ costFrames) (otherSite : i = 24 → j ≠ 221) :
    s.select i j x mem req = s.base.select i j x mem req := by
  simp only [costFrames,List.mem_cons,List.not_mem_nil,or_false] at active
  rcases active with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | rfl | exact LinkServices.ordinary (by decide) (otherSite rfl)

theorem cost_slice (active : i ∈ costFrames) (slice : rowSlice i j = true) :
    i = 24 ∧ j = 86 := by
  simp only [rowSlice,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at slice
  obtain ⟨h,rfl⟩ := slice
  rcases h with rfl | rfl
  · exact False.elim ((by decide : 23 ∉ costFrames) active)
  exact ⟨rfl,rfl⟩

theorem cost_deref :
    (derefRows (α := α) (T := T) 24 86 mem req).meets
      ((costMethod radix 24 86).good 24 86 mem req) := by
  rw [derefRows,dite_eq_left (by rfl)]
  split
  · rename_i v eq
    exact ⟨rfl,eq,rfl⟩
  exact trivial


end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
