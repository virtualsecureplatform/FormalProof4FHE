module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshDigitCountVisit

@[expose] public section
/-! Install the direct length call and use the existing batch scan handlers. -/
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
open Loop.Wiring.Scratch (middle)
variable {note : Erasure.Annotation α T}

theorem read_middle (ok : (Loop.Middle.install table).Handles obj setup w device)
    (active : middle i j = true) (site : Loop.Middle.expected i j = some d)
    (semantics : ∀ m xs, Loop.Middle.perform table.cleanup i j d m xs =
      (f m xs).map (fun v => ⟨v,[]⟩)) :
    ReadOnlyAt (Erasure.instrument device note) i j f := by
  intro x m q r y hit
  obtain ⟨⟨ans,target⟩,ret,eq⟩ := Option.map_eq_some_iff.mp hit
  cases eq
  have ran := (Loop.Middle.intervening ok ret active).1
  simp only [Loop.Middle.evaluate,site,Option.bind_eq_bind,Option.bind_some] at ran
  cases decl : q.func <;> rw [decl] at ran <;> try contradiction
  simp only [semantics] at ran
  split at ran <;> try contradiction
  obtain ⟨_,val,eq⟩ := Option.map_eq_some_iff.mp ran
  cases eq
  exact ⟨val,rfl⟩

def LinkServices.countSelect (s : LinkServices α T) :
    ∀ i j, Base T → (m : Heap) → (q : Request) → ServiceAction α T i j m q
  | 19,49,_,_,_ => installRead rfl vecLen
  | i,j,x,m,q => s.base.select i j x m q

def LinkServices.counted (s : LinkServices α T) : LinkServices α T :=
  { s with base := { s.base with select := s.countSelect } }

theorem LinkServices.count_methods {test : DigitTest} {dims : Dimensions}
    (ok : (linkTable radix other ad r reader checker
      (((s.counted.inputTests test).cipher dims).gates.stamps.prepared writer₀ schedule radix)).Handles
      obj setup w device) :
    CountMethods (monitored (linkTable radix other ad r reader checker
      (((s.counted.inputTests test).cipher dims).gates.stamps.prepared writer₀ schedule radix))
      obj setup w device) := by
  refine ⟨((Loop.Middle.installed _).realizes ok).instrumented _,
    (Loop.Middle.protects ok).instrumented _,?_,?_,?_⟩
  · exact LinkServices.protected_read ok rfl rfl (fun _ _ _ => rfl)
  · exact read_middle (d := 503) ok rfl rfl (fun _ _ => rfl)
  exact read_middle (d := 153) ok rfl rfl (fun _ _ => rfl)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
