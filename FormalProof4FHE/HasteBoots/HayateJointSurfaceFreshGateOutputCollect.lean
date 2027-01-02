module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGateOutputViews

@[expose] public section
/-! Identify the source address for every borrowed mask and final accumulator. -/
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
theorem local_vector {decl : Nat} (tr : Transition lib i j mem after)
    (slices : Slicing lib) (slot : mem (.localSlot d) = .vector rows)
    (method : Parents.sliceFn i j = some decl) (which : decl ≠ 205)
    (pc : producer i j = some (idx,decl)) (one : Parents.unary i j = true)
    (arg : carries i j 0 target = true)
    (separate : apart i j off 2 2 target = true)
    (ref : ∀ m, readPart i j off 2 target m = some (localPointer d))
    (quiet : keeps [d] i j = true) :
    after (.localSlot idx) = .pointer (.root (.localSlot d)) (some rows.length) := by
  apply vec_received tr slices method which pc one arg
    (fun _ ops => ops.set separate ref) quiet
  intro m saved
  rw [Addr.load,(saved.slot_eq List.mem_cons_self).trans slot]
  rfl

theorem relay_views (pre : Bool) (slices : Slicing lib)
    (tr : Transition lib (relayMethod pre) (rowHead pre) mem after)
    (slot : mem (.localSlot (relayLocal pre 2)) = .pointer ptr (some rows.length))
    (load : ptr.load mem = some (.vector rows)) (out : OuterAddr ptr) :
    ViewRows (relayLocal pre 0) after ptr rows := by
  apply receive_views (target := relayLocal pre 1) (keep := [])
    (sTy := if pre then 24402 else 11787) (rTy := 11274) (mTy := 533)
    (tTy := if pre then 24401 else 11786)
    tr slices (by cases pre <;> rfl) (by cases pre <;> rfl) (by cases pre <;> rfl)
    (by cases pre <;> rfl) slot (by cases pre <;> rfl) (by cases pre <;> rfl)
    (by cases pre <;> rfl)
  exact fun _ held => (held.load out).trans load

theorem mask_views (pre : Bool) (slices : Slicing lib) (host : Foreign lib)
    (first : Transition lib (relayMethod pre) (maskHead pre) mem mid)
    (second : Transition lib (relayMethod pre) (maskLast pre) mid after)
    (slot : mem (.localSlot (outputSlot pre)) = .vector rows) :
    ViewRows (relayLocal pre 5) after (outputAddress pre) rows := by
  have ptr := local_vector (target := relayLocal pre 8) (off := 8) (idx := relayLocal pre 7)
    (decl := 178) first slices slot (by cases pre <;> rfl) (by decide)
    (by cases pre <;> rfl) (by cases pre <;> rfl) (by cases pre <;> rfl)
    (by cases pre <;> rfl) (fun _ => by cases pre <;> rfl) (by cases pre <;> rfl)
  apply receive_views (target := relayLocal pre 6) (keep := [outputSlot pre])
    (sTy := if pre then 24406 else 11791) (rTy := 11274) (mTy := 533)
    (tTy := if pre then 24405 else 11790)
    second slices (by cases pre <;> rfl) (by cases pre <;> rfl) (by cases pre <;> rfl)
    (by cases pre <;> rfl) ptr (by cases pre <;> rfl) (by cases pre <;> rfl)
    (by cases pre <;> rfl)
  intro m held
  have saved := retain (keep := [outputSlot pre]) first host (by cases pre <;> decide +kernel)
  rw [Addr.load,((saved.trans held).slot_eq List.mem_cons_self).trans slot]
  rfl

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
