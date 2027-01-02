module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGateSourcePrepared

@[expose] public section
/-! Follow the successful branch, the payload move and the slice loan of each v17 adapter. -/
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
open HayateRustUllbcMirror (Mirror)
open Parents (atCell)
variable {row obj₀ : Datum} {contents : List Datum}
variable {wire : Bool} {response : Conversion} {outputs : List Datum}
    {program : Datum} {vals₀ : List Datum}
def viewPC (wire : Bool) := if wire then 10 else 8
def viewSlot (wire : Bool) := if wire then 22 else 18
def forwardPC (wire : Bool) := if wire then 14 else 12
def forwardSlot (wire : Bool) := if wire then 21 else 17
def forwardedTo (wire : Bool) := if wire then 3 else 4

theorem conversion_success (wire : Bool)
    (path : Walk lib (adapterId wire) [branchPc wire,inspectPc wire,extractPc wire] mem after)
    (result : mem (.localSlot 8) = response.result (resultDecl wire)) :
    ∃ rows, response = .ok rows ∧ after (.localSlot 6) = .vector rows := by
  obtain ⟨m,branch,tail⟩ := path.uncons
  obtain ⟨m',inspect,rest⟩ := tail.uncons
  exact extract_return rest.single (inspect_return inspect (branch_return branch result))

theorem loan_result (wire : Bool) (adapts : Adapts lib ad)
    (step : Transition lib (adapterId wire) (viewPC wire) mem after)
    (held : mem (.localSlot 6) = .vector rows) :
    after (.localSlot (viewSlot wire)) = .pointer (.root (.localSlot 6)) (some rows.length) := by
  cases wire
  · refine conversion_slice (fn := 28) (slot := 19) step adapts.forwarded rfl rfl rfl held ?_
    intro m ops
    apply ops.extract (lo := 9) (len := 2) held rfl
    exact fun _ _ => rfl
  refine conversion_slice (fn := 34) (slot := 23) step adapts.borrowed rfl rfl rfl held ?_
  intro m ops
  apply ops.extract (lo := 11) (len := 2) held rfl
  exact fun _ _ => rfl

theorem forwarded_loan (wire : Bool)
    (body : Locals (adapterId wire) (forwardPC wire) mem mid)
    (ref : mem (.localSlot (viewSlot wire)) = .pointer ptr (some k)) :
    mid (.localSlot (forwardSlot wire)) = .pointer ptr (some k) := by
  cases wire
  · exact body.slice (lo := 0) (a := 2644) (b := 2641) (c := 533) (e := 2643) ref rfl rfl
  exact body.slice (lo := 0) (a := 2907) (b := 958) (c := 533) (e := 2906) ref rfl rfl

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
