module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshHeaderContextPath

@[expose] public section
/-! Follow map_err, branch and the discriminant test for both context result types. -/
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

def HeaderSite.ctxControl (h : HeaderSite) := h.ctxOutput - (if h.main then 1 else 2)

set_option maxHeartbeats 28000000 in
theorem context_transfer (path : Walk lib h.site.1 h.ctxOps mem after) :
    Transfers h.ctxTag h.ctxFlow (mem (.localSlot h.ctxOutput))
      (after (.localSlot h.ctxControl)) := by
  cases h
  case single =>
    obtain ⟨mid,map,rest⟩ := path.uncons
    exact Transfers.trans (midTag := 644) (raw := mid (.localSlot 36))
      (transfer_step map (by decide +kernel) (by decide +kernel))
      (transfer_step rest.single (by decide +kernel) (by decide +kernel))
  case batched =>
    obtain ⟨mid,map,rest⟩ := path.uncons
    exact Transfers.trans (midTag := 644) (raw := mid (.localSlot 203))
      (transfer_step map (by decide +kernel) (by decide +kernel))
      (transfer_step rest.single (by decide +kernel) (by decide +kernel))
  all_goals exact transfer_step path.single (by decide +kernel) (by decide +kernel)

theorem context_test {tag : Nat} (test : Transition lib h.site.1 h.ctxTest mem after)
    (branch : mem (.localSlot h.ctxControl) = .data h.ctxFlow (some tag) [val]) :
    after (.localSlot h.ctxControl) = .data h.ctxFlow (some tag) [val] := by
  apply test.observed
  intro x gas depth
  rw [←overwrite branch]
  cases h <;> rfl

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
