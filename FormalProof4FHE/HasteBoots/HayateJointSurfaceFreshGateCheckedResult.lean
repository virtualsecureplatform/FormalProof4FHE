module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGateCheckedCall

@[expose] public section
/-! Invert Rust Result::branch at the two normalization calls. An error cannot reach tuple extraction. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustUllbcHeap (Datum Heap Root)
open HayateRustUllbcHeap renaming Address → Addr
open HayateRustUllbcCall (Reply Request prepare resolve)
open HayateRustUllbcMove (takeAll)
open HayateRustUllbc (Invocation End BasicBlock)
open HayateRustUllbcEffects (base destination follow store_away Path Change effects)
open HayateRustUllbcWriteback (Updates)
open HayateRustUllbcRelocate (push value)
open HayateRustUllbcRelocate renaming address → migrate
open HayateRustUllbcStore (replace root_eq)
noncomputable section
set_option maxHeartbeats 4800000
set_option maxRecDepth 44000

namespace MachineCode.Blocks.Fresh
open Parents (Locals carries keeps moved_slot Before mutableAt)
open Loop.Wiring (Kept)
open Loop.Wiring.Prelude (Transition Walk)
open Loop.Wiring.Scratch (locals_kept args_kept allowed writable operation write_kept)
open Loop (overwrite)
variable {S : Type} {i j k l d n fuel depth idx : Nat} {lib : Imports S}
    {x y : S} {mem post after mid src dst current taken : Heap} {xs : List Datum} {ans : Reply}
    {p : Passage S} {ps : List (Passage S)} {ev : Receipt} {bb : BasicBlock} {req : Request}
    {keep : List Nat} {code : End} {loans : List Path} {cs : List Change} {inv : Invocation}
    {loc : Root} {ptr : Addr} {r : Datum}
variable {pc : Option Nat} {event : Option Receipt} {written : Heap} {hold : List Nat}
open Parents (apart readPart)
open Loop (Incoming uniqueFrom)
variable {wkr : Nat} {val : Datum} {off len transcript : Nat}
    {tail : List Datum} {pcs : List Nat} {origin : Heap}
variable {srcPC target : Nat}
open HayateRustUllbc renaming Operand → RustOperand, Step → RustStep
open HayateRustUllbcBranchReads (present)
open Parents (localPointer)
open HayateRustCalls (Call)
open HayateRustAccepted (Surface)
open HayateRustEntry (Entry)
open HayateRustVerifiers (role)
variable {α : Type} {ops : List RustOperand} {rs : List Root} {reg : Nat} {site₀ : HeaderSite}
    {bucket : Heap} {pick : Decode α S} {entry : Input α S} {a : Call α}
    {packet : Datum} {api : Surface} {b : Bool} {fields₀ : HeaderData}
open Parents (Main Front)
open HayateRustUllbcEffects (base)
open Loop.Wiring (Outer)
open Loop.Wiring.Prelude (Radix Other)
open Loop.Wiring.Prelude renaming Methods → PreludeMethods
open WhirProofBytes (Index Vec)
variable {radix : Radix} {other : Other} {data : Bool → Vec (Vec Index)} {ℓ : Nat}
    {h : HeaderSite} {v : Entry} {rs₀ : List Datum} {tgt : Datum}
open Parents (Nested Sends ambient)
open HayateRustUllbcRelocate (map_eq)
open HayateRustMir (SiteRef)
open HayateRustSource (sourceBody count)
open Erasure (State)
variable {T : Type} {machine : Imports (State α T)} {point : Decode α (State α T)}
    {input : Input α (State α T)}
open Loop.Wiring.Prelude (okValue)
open HayateRustUllbcEval (tagOrBits)
open NativeRootMessage (Digest)
variable {m₁ m₂ m₃ m₄ m₅ : Heap} {err : Datum} {vals : List Datum}
open Loop.Wiring (Wired)
open Loop.Wiring.Scratch (plainStep resultMem)
open Loop (quiet_frame producer)
open HayateRustUllbcStore (away)
open Loop.StdLib (iterator)
variable {addr p₀ : Addr} {start stop : S} {ps₀ : List (Passage S)}
    {fn : Nat} {w : Datum} {ts : List Digest} {c : Digest}
open Loop.Wiring renaming Kept → SavedSlots, Outer → OuterAddr
variable {f : PureFn}
open Parents (outer_push Existing Foreign walk_kept retain)
variable {solo pre : Bool} {m₀ : Heap} {startPC : Nat} {cells rows : List Datum}
    {p₁ p₂ p₃ : Addr} {ad : StatementAdapters}
open HayateRustSchedule (branch)
open HayateLocations (Version)
open HayateStatementWords (Gate)
open WhirMultiProof (Raw)
variable {ver : Version} {gs : List (Gate ver)} {a₁ a₂ b₁ b₂ : Datum}
    {os bs : List Datum} {key₀ : HeaderData}
open HayateRustUllbcMirror (Mirror)
variable {row obj₀ : Datum} {contents views : List Datum}
variable {mode : ColumnMode} {ref₀ : Datum} {slot₀ : Nat}
open Parents (slice_received vec_received asSlices reborrow Slicing)
variable {sTy rTy mTy tTy : Nat}
variable {tab : Datum} {table₀ : Datum}
variable {dims : Dimensions} {u : TableResult}
def endpointMethod (solo : Bool) := if solo then 19 else 20
def responsePC (solo : Bool) := if solo then 2 else 77
def responseSlot (solo : Bool) := if solo then 15 else 78
def branchSlot (solo : Bool) := if solo then 14 else 77
def tagPC (solo : Bool) := if solo then 4 else 80
def tuplePC (solo : Bool) := if solo then 5 else 82

theorem checked_branch (step : Transition lib (endpointMethod solo) (responsePC solo) mem after)
    (arg : mem (.localSlot (responseSlot solo)) = fields₀.checked solo u) :
    after (.localSlot (branchSlot solo)) = fields₀.flow solo u := by
  apply step.observed
  intro x fuel depth
  rw [←overwrite arg]
  cases u with
  | ok => cases solo <;> rfl
  | error err nz =>
    cases err <;> try contradiction
    all_goals cases solo <;> rfl

theorem checked_tag (step : Transition lib (endpointMethod solo) (tagPC solo) mem after)
    (arg : mem (.localSlot (branchSlot solo)) = fields₀.flow solo u) :
    after (.localSlot (branchSlot solo)) = fields₀.flow solo u := by
  apply step.observed
  intro x fuel depth
  rw [←overwrite arg]
  cases u <;> cases solo <;> rfl

theorem extracted_success (step : Transition lib (endpointMethod solo) (tuplePC solo) mem after)
    (arg : mem (.localSlot (branchSlot solo)) = fields₀.flow solo u) :
    ∃ t live, u = .ok t live := by
  cases u with
  | ok t live => exact ⟨t,live,rfl⟩
  | error err nz =>
    obtain ⟨p,_,_,valid,pc,rfl,_⟩ := step
    have exec : (source (endpointMethod solo) (tuplePC solo)).bind
        (fun b => localSteps b.body p.mem) = some p.middle := by
      rw [←pc,valid.hit,Option.bind_some,valid.localRun]
    rw [←overwrite arg] at exec
    have no : (source (endpointMethod solo) (tuplePC solo)).bind
        (fun b => localSteps b.body (replace p.mem (.localSlot (branchSlot solo))
          (fields₀.flow solo (.error err nz)))) = none := by cases solo <;> rfl
    rw [no] at exec
    contradiction

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
