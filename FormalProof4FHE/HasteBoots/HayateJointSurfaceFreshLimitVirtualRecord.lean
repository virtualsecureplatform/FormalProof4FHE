module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLimitVirtualPlan

@[expose] public section
/-! Read both Rust registry builders through their successful Result payloads. -/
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

open HayateRustMir (events)
open HayateRustSimulation (events_append)
open HayateRustUllbcHeap (Root)
open Loop (outgoing outgoing_step)
open Erasure (State)
variable {T : Type} {l limit remaining : Nat} {D : Type} {mark : D} {pc : Option Nat}
    {ps₀ : List (Passage S)} {rule : Nat → Heap → Nat → Prop}
    {origin : Heap} {machine : Imports (State α T)} {point : Decode α (State α T)}
    {input : Input α (State α T)}
variable {start stop : State α T} {path : List (Passage (State α T))}
    {dst src : Nat}
variable {g : DigestLoop} {part part' : LoopPart}
variable {v₀ : LoopBound} {s₀ : Nat}
open Parents (mutableAt)
open Loop.Wiring.Scratch (plainStep resultMem)
open Loop.Wiring (Wired)
open Loop (quiet_frame producer)
open HayateRustUllbcEffects (Change effects)
open HayateRustUllbcStore (away replace root_eq)
variable {r : Nat} {cs : List Change} {w : Datum}

open Loop.Wiring.Prelude (Walk)
open Parents (readPart)
variable {ℓ tx size : Nat}
open HayateRustUllbcEffects (base)
variable {f : PureFn}
open Parents (Nested)
open HayateRustUllbc (BasicBlock Invocation)
open HayateRustVerifiers (role)
variable {inv : Invocation} {bb : BasicBlock} {it : DigestIter}
    {b : Bool} {v : Entry} {api : Surface} {a₀ a₁ : Addr}
variable {rows slots : List Datum} {cell cfg : Datum} {root : Root} {pcs : List Nat}
variable {a₂ : Addr} {mid : Heap} {out : Datum} {srcTag dstTag fn : Nat}
    {cols : List Datum} {payload : Datum} {sourceRows : List Datum}
variable {site : Bool} {response : Datum} {names : List Nat}
    {width : Nat} {spec : Fin n → HayateLookupRequests.Spec width}

def stackFrame (b : Bool) : Nat := if b then 14 else 16

/-- The two wrappers have the same final six blocks, offset by 18. -/
def stackPC (b : Bool) (k : Nat) := if b then k else k - 18

def stackReg (b : Bool) (k : Nat) := if b then k else k - 26

def virtualOutput (b : Bool) : Datum → Bool
  | .data 315 (some 0) [.tuple [.vector rs,.vector _]] =>
      rs.map slotOrdinals == registryOrdinals b
  | .data 315 (some 1) [_] => true
  | _ => false

theorem virtual_shape (valid : virtualOutput b (.data 315 (some 0) [payload]) = true) :
    ∃ rs fs, payload = .tuple [.vector rs,.vector fs] ∧ RequestShape rs := by
  unfold virtualOutput at valid
  split at valid <;> try contradiction
  all_goals rename_i eq
  all_goals cases eq
  exact ⟨_,_,rfl,registry_shape (beq_iff_eq.mp valid)⟩

structure VirtualMethods (lib : Imports S) : Prop where
  clean : lib.cleanup = Parents.discard
  registry : ∀ b x m q ans y,
    lib.foreign (stackFrame b) (stackPC b 91) x m q = some (ans,y) →
      virtualOutput b ans.value = true
  requests : ∀ b, ReadOnlyAt lib (stackFrame b) (stackPC b 110) derefVec
  forms : ∀ b, ReadOnlyAt lib (stackFrame b) (stackPC b 116) derefVec

theorem VirtualMethods.result (methods : VirtualMethods lib)
    (tr : Transition lib (stackFrame b) (stackPC b 91) mem after)
    (ok : after (.localSlot (stackReg b 165)) = .data 315 (some 0) [payload]) :
    ∃ rs fs, payload = .tuple [.vector rs,.vector fs] ∧ RequestShape rs := by
  obtain ⟨p,_,_,valid,here,rfl,rfl⟩ := tr
  obtain ⟨ev,_,_,sent,_,result⟩ := Loop.produced
    (d := stackReg b 165) (fn := 370) (by cases b <;> decide +kernel) valid here
  have checked := methods.registry b _ _ _ _ _ sent
  rw [←result,ok] at checked
  exact virtual_shape checked


end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
