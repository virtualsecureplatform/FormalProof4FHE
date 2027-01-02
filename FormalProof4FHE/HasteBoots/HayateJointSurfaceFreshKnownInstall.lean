module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshKnownOperands

@[expose] public section
/-! Select the checked operand readers for the public input helper and the actual nested point implementation. -/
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
open Erasure (written)
open Logged (Script Op)
open HayateRustUllbcHeap renaming Address → Addr
open HayateTypedInput (typed marker)
variable {D : Type} {v : D} {label : Bytes} {width n : Nat}
    {start stop : State α T} {respond : List Nat → D}
open HayateRustUllbcHashState (message encode)
open HayateRustUllbcRelocate (value push pop map_eq)
open Loop.Wiring.Prelude (okValue)
variable {compute : PairMethod} {test₀ : DigitTest} {dims : Dimensions}
    {bytes₀ : Option Bytes} {tr ptr tablePtr : Addr} {words : List Datum}
structure KnownMethods (machine : Imports (State α T)) (compute : PairMethod) : Prop where
  point : PointMethods machine compute
  context : Records machine 59 0 (quietRead stampRead)
  values : Records machine 59 6 (quietRead pointValues)
  copy : Records machine 59 10 (quietRead copyValues)
  norm : Records machine 59 12 (quietRead projectedValues)
  message : Records machine 59 14 knownRecord
  vars : Records machine 59 19 (quietRead (profileReader 0))
  width : Records machine 59 21 (quietRead (profileReader 1))

def LinkServices.knownSelect (s : LinkServices α T) :
    ∀ i j, Base T → (m : Heap) → (q : Request) → ServiceAction α T i j m q
  | 59,0,_,_,_ => installRead rfl stampRead
  | 59,6,_,_,_ => installRead rfl pointValues
  | 59,10,_,_,_ => installRead rfl copyValues
  | 59,12,_,_,_ => installRead rfl projectedValues
  | 59,14,x,m,q => knownWrite x m q
  | 59,19,_,_,_ => installRead rfl (profileReader 0)
  | 59,21,_,_,_ => installRead rfl (profileReader 1)
  | i,j,x,m,q => s.base.select i j x m q

def LinkServices.known (s : LinkServices α T) : LinkServices α T :=
  { s with base := { s.base with select := s.knownSelect } }

theorem LinkServices.known_methods
    (ok : (linkTable radix other ad r reader checker
      ((((s.known.points compute).counted.inputTests test₀).cipher dims).gates.stamps.prepared
        writer₀ schedule radix)).Handles obj setup w device) :
    KnownMethods (monitored (linkTable radix other ad r reader checker
      ((((s.known.points compute).counted.inputTests test₀).cipher dims).gates.stamps.prepared
        writer₀ schedule radix)) obj setup w device) compute := by
  refine ⟨LinkServices.point_methods ok,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals
    apply recorded_at ok
    intro x m q
    rw [link_select (by rfl)]
  · exact records_read (ordinary := rfl) stampRead
  · exact records_read (ordinary := rfl) pointValues
  · exact records_read (ordinary := rfl) copyValues
  · exact records_read (ordinary := rfl) projectedValues
  · exact records_known
  · exact records_read (ordinary := rfl) (profileReader 0)
  exact records_read (ordinary := rfl) (profileReader 1)

theorem recorded_read (read : Records machine i j (quietRead f)) : ReadOnlyAt machine i j f := by
  intro _ _ _ _ _ sent
  obtain ⟨_,⟨eq,kept,_⟩,_⟩ := read _ _ _ _ _ sent
  exact ⟨eq,kept⟩

theorem KnownMethods.unit (methods : KnownMethods machine compute) :
    ReadOnlyAt machine 59 14 (fun _ _ => some (.tuple [])) := by
  intro _ _ _ _ _ sent
  obtain ⟨_,⟨rfl,_⟩,_⟩ := methods.message _ _ _ _ _ sent
  exact ⟨rfl,rfl⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
