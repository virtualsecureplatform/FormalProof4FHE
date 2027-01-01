module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshOracleLifetime

@[expose] public section
/-! Read the public columns at the exact moment each collector receives its arguments. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustCalls (Call)
open HayateRustMir (Tick SiteRef)
open HayateRustUllbcHeap (Datum Heap)
open HayateRustUllbcHeap renaming Address → Addr
open HayateRustUllbcCall (Reply Request prepare)
open HayateRustUllbcRelocate (push value)
open HayateRustUllbcRelocate renaming address → migrate
open HayateRustAccepted (Surface)
open HayateRustEntry (Entry)
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 30000

namespace MachineCode.Blocks.Fresh
open Parents (Locals carries keeps moved_slot Sends Before)
open Loop.Wiring (Kept Outer)
open Loop.Wiring.Scratch (locals_kept prepared_kept)
variable {α S : Type} {i j k n d fuel depth : Nat} {a : Call α}
    {lib : Imports S} {pick : Decode α S} {entry : Input α S}
    {x y : S} {mem post after taken middle : Heap} {xs : List Datum} {ans : Reply}
    {p : Passage S} {ps : List (Passage S)} {ev : Receipt} {lift : Bool}
    {keep : List Nat} {ptr : Addr} {raw : Datum} {cells : PortCells}
open HayateRustUllbcMirror (Mirror)
open HayateRustUllbcRelocate (map_eq)
variable {ys : List Datum} {req : Request}
open Loop (overwrite Incoming uniqueFrom)
open Loop.Wiring.Prelude (observedSlot Transition)
open Parents (apart reborrow)
variable {m₁ m₂ m₃ m₄ m₅ m₆ : Heap} {err : Datum} {f : PureFn}
variable {bs : BorrowSite} {s : ScheduleSite} {fn : Nat} {rows : List Datum}
open Loop.Wiring.Prelude (ReadOnly clear)
variable {q : Passage S} {m₇ : Heap}
variable {e : Receipt} {z : Heap} {rs : ScheduleRefs}
open HayateRustVerifiers (role)
variable {b : Bool} {v : Entry} {r : Passage S}
variable {idx : Nat} {w : Heap}
open Parents (Nested ambient outer_push Foreign Existing walk_kept retain)
open Loop.Wiring.Prelude (Walk Other)
open HayateRustUllbcEffects (base)
variable {a₀ a₁ : Addr} {origin : Heap} {api : Surface} {ℓ : Nat} {num : Option Nat}
open HayateRustUllbc (Place)
open HayateRustUllbcMove (take)
open HayateRustUllbcHeap (operand)
open HayateRustUllbcStore (replace root_eq)
variable {src dst tmp off ty ty' : Nat} {place : Place}
open Loop.Wiring.Prelude (Radix GateSlice)
open Loop (indexAt countWith)
open Parents (Main rotation switching Front)
variable {solo : Bool} {packet : Datum} {radix : Radix} {other : Other}
open Loop.Wiring.Prelude renaming Methods → PreludeMethods
open Parents (mainAddress switchAddress atCell Pass)
open NativeRootMessage (Digest)
variable {bank : Bool → List Digest} {ds : List Digest} {front : Bool}
open Parents (localPointer transfer Slicing)
variable {pre : Bool} {m₀ : Heap}
variable {pcs : List Nat} {id : Nat}
open HayateRustUllbcRelocate (pop pop_push addr_inverse value_inverse)
variable {param : Addr} {out : Datum} {r₀ : RosterMethods}
open HayateRustUllbc (Invocation)
open HayateRustUllbcCall (resolve)
open HayateRustUllbcExit (leave)
open HayateRustUllbcEval (tagOrBits)
variable {inv : Invocation} {child : Child S} {current written : Heap}
    {input : Datum} {op : ResultOp} {fromTag toTag : Nat}
def LiveColumns (s : ScheduleSite) (mem : Heap) (ds : List Digest) :=
  ∃ param ptr, s.columnRef.load mem = some (columnVector param ptr ds.length) ∧
    Loop.Wiring.Outer ptr ∧ Stored mem ptr ds

theorem KeyOrigin.columns (init : KeyOrigin lib entry packet k)
    (data : BankStart entry bank) (svc : OracleMethods lib r₀)
    (std : PreludeMethods lib radix other) (read : ReadOnlyAt lib 19 38 (keyRadix radix))
    (one : v = .direct16 → k = 1)
    (reach : Reach lib pick entry (collectorSite b v).path.method x mem xs ans y a)
    (prior : Before lib (collectorSite b v).path.method (collectorSite b v).startPC
      (enter (collectorSite b v).path.method mem xs) after)
    (saved : Loop.Wiring.Kept (collectorSite b v).protectedSlots after taken) :
    LiveColumns (collectorSite b v) taken (bank b) := by
  have key : ∀ solo, collectorSite b v = keySite solo →
      KeyFrame solo k (enter (collectorSite b v).path.method mem xs) := by
    intro solo eq
    rw [eq] at reach ⊢
    refine (init.frame reach ?_).1
    rintro rfl
    apply one
    cases b <;> cases v <;> first | rfl | contradiction
  obtain ⟨param,ptr,held,out,secure,load⟩ := column_lifetime pick a init svc std read key
    (fun _ => init.before_oracle data one reach) prior
  refine ⟨param,ptr,?_,out,?_⟩
  · rw [ScheduleSite.columnRef,Addr.load,saved.slot_eq (by simp [ScheduleSite.protectedSlots]),held]
    rfl
  unfold Stored
  rw [saved.load out]
  cases b with
  | true =>
    rw [collector_method] at prior load
    exact (rotation_saved init.storage init.host prior (by cases v <;> rfl)).load out load
  | false =>
    let solo := HayateRustRoles.singleGate v
    have site : collectorSite false v = keySite solo := by cases v <;> rfl
    have start := key solo site
    rw [site] at prior load start
    have live := init.storage.key_live start std read prior (by cases v <;> rfl)
    rw [live.inputs.load (secure (by cases v <;> rfl))]
    exact load

theorem KeyOrigin.collector_columns (init : KeyOrigin lib entry packet k)
    (data : BankStart entry bank) (svc : OracleMethods lib r₀)
    (std : PreludeMethods lib radix other) (read : ReadOnlyAt lib 19 38 (keyRadix radix))
    (loans : VectorLoans lib) (one : entry.api.kind = .direct16 → k = 1)
    (visit : VisitedFrame lib pick entry fuel depth (role b entry.api.kind) x mem xs post ans y a ps)
    (seen : Occurs ps (collectorSite b entry.api.kind).collectPC p) (event : p.event = some ev) :
    LiveColumns (collectorSite b entry.api.kind) ev.taken (bank b) := by
  obtain ⟨_,m,prior,saved⟩ := init.inputs std read loans one visit seen event
  have reach := visit.1
  rw [←collector_method] at reach prior
  exact init.columns data svc std read one reach prior saved

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
