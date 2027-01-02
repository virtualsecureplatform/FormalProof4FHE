module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshHeaderContextTransfer

@[expose] public section
/-! Exclude the error variants using the payload move on the path to the header. -/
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

theorem context_extract_failure (step : Transition lib i j mem after)
    (failure : (source i j).bind (fun b => localSteps b.body mem) = none) : False := by
  obtain ⟨p,_,_,valid,pc,rfl,_⟩ := step
  rw [←pc,valid.hit,Option.bind_some,valid.localRun] at failure
  contradiction

theorem ToHeader.no_failure (run : ToHeader h mem bucket)
    (failure : (source h.site.1 h.site.2).bind
      (fun b => localSteps (b.body.take h.pack) mem) = none) : False := by
  obtain ⟨_,hit,finish⟩ := run
  rw [hit,Option.bind_some,finish] at failure
  contradiction

theorem context_no_error (tail : Walk lib h.site.1 h.ctxTail mid mem)
    (run : ToHeader h mem bucket)
    (error : mid (.localSlot h.ctxControl) = .data h.ctxFlow (some 1) [err]) : False := by
  cases h
  case single | batched =>
    apply context_extract_failure tail.single
    rw [←overwrite error]
    rfl
  all_goals
    rw [tail.finish] at run
    apply run.no_failure
    rw [←overwrite error]
    rfl

theorem context_success
    (ops : Walk lib h.site.1 h.ctxOps m₁ m₂)
    (test : Transition lib h.site.1 h.ctxTest m₂ mid)
    (tail : Walk lib h.site.1 h.ctxTail mid mem)
    (run : ToHeader h mem bucket) :
    ∃ v, m₁ (.localSlot h.ctxOutput) = okValue h.ctxTag v ∧
      mid (.localSlot h.ctxControl) = okValue h.ctxFlow v := by
  rcases context_transfer ops with ⟨v,called,branch⟩ | ⟨err,branch⟩
  · exact ⟨v,called,context_test test branch⟩
  exact False.elim (context_no_error tail run (context_test test branch))

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
