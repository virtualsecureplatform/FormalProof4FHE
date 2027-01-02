module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshStampInstall

@[expose] public section
/-! Derive the loop semantics from the actual configured import table. -/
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

theorem LinkServices.meets_at {check : Heap → Request → Reply → Prop}
    (ok : (linkTable radix other ad r reader checker s).Handles obj setup w device)
    (base : baseSite ad r checker i j = true)
    (good : ∀ x m q, (s.select i j x m q).meets (check m q)) :
    ∀ x m q ans y, (monitored (linkTable radix other ad r reader checker s)
      obj setup w device).foreign i j x m q = some (ans,y) → check m q ans := by
  intro x m q ans y call
  obtain ⟨⟨out,next⟩,executed,eq⟩ := Option.map_eq_some_iff.mp call
  cases eq
  obtain ⟨_,resp⟩ := ok.response _ _ _ _ _ _ _ executed
  rw [link_select base] at resp
  exact ServiceAction.meets.result (good _ _ _) resp

theorem LinkServices.read_at
    (ok : (linkTable radix other ad r reader checker s).Handles obj setup w device)
    (base : baseSite ad r checker i j = true)
    (ordinary : Cells.deferred i j = false)
    (site : ∀ x m q, s.select i j x m q = installRead ordinary f) :
    ReadOnlyAt (monitored (linkTable radix other ad r reader checker s) obj setup w device)
      i j f := by
  refine LinkServices.meets_at (check := fun m q ans =>
    f m q.values = some ans.value ∧ ans.changes = []) ok base ?_
  intro x m q
  rw [site]
  exact installRead_meets ordinary f

theorem LinkServices.stamp_methods
    (ok : (linkTable radix other ad r reader checker
      (s.stamps.prepared writer₀ schedule radix)).Handles obj setup w device) :
    StampMethods (monitored (linkTable radix other ad r reader checker
      (s.stamps.prepared writer₀ schedule radix)) obj setup w device) := by
  constructor
  · exact LinkServices.read_at ok rfl rfl (fun _ _ _ => rfl)
  · exact LinkServices.read_at ok rfl rfl (fun _ _ _ => rfl)
  · exact LinkServices.read_at ok rfl rfl (fun _ _ _ => rfl)
  · exact LinkServices.meets_at (check := fun m q ans => stampAdvance m q.values = some ans)
      ok rfl (fun _ _ _ => editAction_meets rfl rfl stampAdvance stamp_admissible)
  · exact LinkServices.read_at ok rfl rfl (fun _ _ _ => rfl)
  exact LinkServices.meets_at (check := fun m q ans => pushSources m q.values = some ans)
    ok rfl (fun _ _ _ => editAction_meets rfl rfl pushSources push_admissible)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
