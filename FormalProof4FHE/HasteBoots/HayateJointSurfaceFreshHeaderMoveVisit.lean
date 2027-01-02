module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshHeaderMovePack

@[expose] public section
/-! Reduce a reached header call to its pre-assembly local heap and the preserved memory. -/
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

def ReadTuple (h : HeaderSite) (bucket taken : Heap) (fields₀ : HeaderData) :=
  (h.layout.map bucket).mapM (derefHeader taken) = some (fields₀.fields h)

theorem AtHeader.read (reached : AtHeader site₀ mem bucket taken xs)
    (loads : ReadTuple site₀ bucket taken fields₀) :
    headerFields taken xs = some (fields₀.fields site₀) := by
  obtain ⟨u,v,rfl⟩ := reached.argument
  refine header_fields ?_ loads
  change (taken (.localSlot site₀.localTuple)).present = _
  rw [reached.tuple]
  rfl

theorem visible_tuple (h : HeaderSite) (valid : p.Valid (handler lib fuel depth) lib.cleanup h.site.1)
    (pc : p.number = h.site.2) (event : p.event = some ev) :
    ∃ bucket, AtHeader h p.mem bucket ev.taken ev.request.values := by
  have got := valid.called
  rw [event] at got
  obtain ⟨⟨_,_,term⟩,inv⟩ := got.visible
  have hit := valid.hit
  rw [pc] at hit
  exact header_packed h hit term valid.localRun inv.prepared

def ReachedTuple (lib : Imports S) (pick : Decode α S) (entry : Input α S)
    (h : HeaderSite) (mem bucket taken : Heap) :=
  ∃ x pre vs ans y a,
    Reach lib pick entry h.site.1 x pre vs ans y a ∧
    Before lib h.site.1 h.site.2 (enter h.site.1 pre vs) mem ∧
    ToHeader h mem bucket ∧ Loop.Wiring.Kept h.savedSlots mem taken

def TupleReady (lib : Imports S) (pick : Decode α S) (entry : Input α S)
    (h : HeaderSite) (fields₀ : HeaderData) :=
  ∀ mem bucket taken, ReachedTuple lib pick entry h mem bucket taken →
    ReadTuple h bucket taken fields₀

open Erasure (State)
variable {T : Type} {machine : Imports (State α T)} {point : Decode α (State α T)}
    {input : Input α (State α T)}

theorem HeaderCells.read (cells : HeaderCells machine point input b taken xs)
    (ready : TupleReady machine point input (headerSite b input.api.kind) fields₀) :
    headerFields taken xs = some (fields₀.fields (headerSite b input.api.kind)) := by
  let h := headerSite b input.api.kind
  obtain ⟨_,_,_,_,_,_,_,_,_,_,p,ev,visit,seen,hit,_,_,rfl,rfl⟩ := cells
  obtain ⟨bucket,atCall⟩ := visible_tuple h (seen.valid visit.2.2.2) seen.pc hit
  exact atCall.read (ready p.mem bucket ev.taken
    ⟨_,_,_,_,_,_,visit.1,seen.prefix_run visit.2.2.2,atCall.prefixRun,atCall.intact⟩)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
