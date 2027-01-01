module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshBankPrefix

@[expose] public section
/-! Locate the public vector before each call that prepares key columns. -/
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
def ScheduleSite.oraclePc : ScheduleSite → Nat
  | .direct => 115
  | .fused => 120
  | .prefixed => 158
  | .singleKey => 121
  | .batchKey => 66

def ScheduleSite.keySlot (site : ScheduleSite) := if site.rotation then 2 else 3

def ScheduleSite.oracleKey (site : ScheduleSite) (a : Addr) :=
  if site.rotation then mainBank a else a

def BankAt (site : ScheduleSite) (origin mem : Heap) (ds : List Digest) :=
  ∃ a, mem (.localSlot site.keySlot) = .pointer a none ∧ Loop.Wiring.Outer a ∧
    (site.rotation = false → SecureRef true a) ∧
    Stored origin (bankField site.rotation (site.oracleKey a)) ds ∧
    Stored mem (bankField site.rotation (site.oracleKey a)) ds

theorem KeyOrigin.before_oracle (init : KeyOrigin lib entry packet k) (data : BankStart entry bank)
    (one : v = .direct16 → k = 1)
    (reach : Reach lib pick entry (collectorSite b v).path.method x mem xs ans y a)
    (prior : Before lib (collectorSite b v).path.method (collectorSite b v).oraclePc
      (enter (collectorSite b v).path.method mem xs) after) :
    BankAt (collectorSite b v) (enter (collectorSite b v).path.method mem xs) after (bank b) := by
  cases b with
  | true =>
    rw [collector_method] at reach prior
    have input := init.main_bank data reach (by cases v <;> decide) (by cases v <;> decide)
    have saved := rotation_saved init.storage init.host prior (by cases v <;> rfl)
    obtain ⟨addr,ref,key⟩ := input
    rw [collector_method]
    refine ⟨addr,?_,key.out,?_,?_,?_⟩
    · cases v <;> exact saved.setup.trans ref
    · cases v <;> intro h <;> contradiction
    · cases v <;> exact key.main
    cases v <;> exact (key.preserved saved).main
  | false =>
    let solo := HayateRustRoles.singleGate v
    have site : collectorSite false v = keySite solo := by cases v <;> rfl
    rw [site] at reach prior ⊢
    have input := init.switch_bank data reach
    have frame := (init.frame reach (fun h => one
      (by cases v <;> first | rfl | contradiction))).1
    have point : (keySite solo).oraclePc ∈ keyPrefix solo := by cases v <;> decide
    have saved := init.storage.key_prefix frame.transcript prior point
    obtain ⟨addr,ref,out,load⟩ := input
    refine ⟨addr,?_,out.outer,fun _ => out,?_,?_⟩
    · cases v <;> exact (saved.slot (by decide)).trans ref
    · cases v <;> exact load
    have here : Stored after (bankField false addr) (bank false) := by
      unfold Stored
      rw [saved.load (ptr := bankField false addr) out]
      exact load
    cases v <;> exact here

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
