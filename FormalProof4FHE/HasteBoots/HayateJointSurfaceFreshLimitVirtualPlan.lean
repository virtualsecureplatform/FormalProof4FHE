module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLimitArgAlgebra

@[expose] public section
/-! Compare ordered request ordinals with the same fixed rotation and switching tables used in the lookup proof. -/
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

def slotOrdinals : Datum → Option (List Nat)
  | .data 310 none [_,.vector slots] => slots.mapM Datum.bits?
  | _ => none

def publicOrdinals {n d : Nat} (spec : Fin n → HayateLookupRequests.Spec d) :=
  List.ofFn fun i => some (List.ofFn fun j => ((spec i).slots j).val)

def registryOrdinals : Bool → List (Option (List Nat))
  | true => publicOrdinals HayateLookupRequests.main
  | false => publicOrdinals HayateLookupRequests.key

/-- The two request tables have 18 and 13 rows, each ranging over at
most three source slots. Rows need not be distinct. -/
theorem registry_size (b : Bool) :
    (registryOrdinals b).length = (if b then 18 else 13) ∧
    (registryOrdinals b).all (fun row => row.any (fun ks => ks.length ≤ 3)) = true := by
  cases b <;> decide +kernel

theorem ordinal_width (hit : slotOrdinals cell = some names) :
    requestWidth cell = some names.length := by
  unfold slotOrdinals at hit
  split at hit <;> try contradiction
  rename_i _ slots₀
  have len : ∀ (xs : List Datum) ys, xs.mapM Datum.bits? = some ys → xs.length = ys.length := by
    intro xs
    induction xs with
    | nil => intro ys eq; cases eq; rfl
    | cons x xs ih =>
      intro ys eq
      rw [List.mapM_cons] at eq
      obtain ⟨_,_,tail⟩ := Option.bind_eq_some_iff.mp eq
      obtain ⟨_,rest,last⟩ := Option.bind_eq_some_iff.mp tail
      cases last
      exact congrArg Nat.succ (ih _ rest)
  rw [requestWidth,←len _ _ hit]

theorem registry_shape (same : rows.map slotOrdinals = registryOrdinals b) :
    RequestShape rows := by
  have checks := registry_size b
  rw [←same,List.length_map] at checks
  refine ⟨by rw [checks.1];split <;> decide,?_⟩
  intro row member
  have good := List.all_eq_true.mp checks.2 _ (List.mem_map_of_mem member)
  cases hit : slotOrdinals row with
  | none => rw [hit] at good; contradiction
  | some xs =>
    rw [hit,Option.any_some,decide_eq_true_eq] at good
    exact ⟨_,ordinal_width hit,good.trans (by decide)⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
