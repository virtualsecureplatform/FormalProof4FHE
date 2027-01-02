module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshHeaderMoveLayout

@[expose] public section
/-! Recover the exact tuple just before its reference is passed to the transcript method. -/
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

def ToHeader (h : HeaderSite) (mem bucket : Heap) :=
  ∃ bb, source h.site.1 h.site.2 = some bb ∧
    localSteps (bb.body.take h.pack) mem = some bucket

structure AtHeader (h : HeaderSite) (mem bucket taken : Heap) (xs : List Datum) : Prop where
  prefixRun : ToHeader h mem bucket
  intact : Loop.Wiring.Kept h.savedSlots mem taken
  argument : ∃ x y, xs = [x,y,localPointer h.localTuple]
  tuple : taken (.localSlot h.localTuple) = .tuple (h.layout.map bucket)

theorem header_pack (h : HeaderSite) (hit : source h.site.1 h.site.2 = some bb)
    (run : localSteps bb.body mem = some mid) :
    ∃ bucket, ToHeader h mem bucket ∧ Loop.Wiring.Kept h.savedSlots mem mid ∧
      mid (.localSlot h.localTuple) = .tuple (h.layout.map bucket) := by
  have checked := header_checked h
  simp only [HeaderSite.checked,hit,Option.any_some,Bool.and_eq_true] at checked
  obtain ⟨bucket,start,rest⟩ := Loop.Wiring.Scratch.splitSteps (n := h.pack) run
  obtain ⟨m,pack,last⟩ := Loop.Wiring.Scratch.splitSteps (n := 1) rest
  refine ⟨bucket,⟨_,hit,start⟩,locals_kept run checked.1.2,?_⟩
  exact ((locals_kept last checked.1.1.2).slot_eq List.mem_cons_self).trans
    (packed_roots pack checked.1.1.1)

theorem header_packed (h : HeaderSite) (hit : source h.site.1 h.site.2 = some bb)
    (term : bb.exit = .call inv d n)
    (run : localSteps bb.body mem = some mid) (prep : prepare mid inv = some (req,taken)) :
    ∃ bucket, AtHeader h mem bucket taken req.values := by
  have checked := header_checked h
  simp only [HeaderSite.checked,hit,Option.any_some,term,Bool.and_eq_true,beq_iff_eq] at checked
  obtain ⟨bucket,start,held,tuple⟩ := header_pack h hit run
  obtain ⟨call,kept⟩ := fixed_args hit term run prep checked.2.1.1 checked.2.2
  refine ⟨bucket,start,held.trans (kept.thin (by simp)),?_,
    (kept.slot_eq List.mem_cons_self).trans tuple⟩
  have pointer := header_pointer h call
  obtain ⟨_,arity,_,_,_⟩ := HayateRustUllbcCall.prepared prep
  have len := arity.trans checked.2.1.2
  generalize req.values = ds at len pointer ⊢
  rcases ds with _|⟨u,_|⟨v,_|⟨w,_|ds⟩⟩⟩ <;> try contradiction
  exact ⟨u,v,by rw [show w = _ from Option.some.inj pointer]⟩
  simp at len

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
