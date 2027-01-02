module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshHeaderContextStage

@[expose] public section
/-! Relate the staged vector to a successful nested frame in the same execution. -/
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

def ContextReturned (lib : Imports S) (pick : Decode α S) (entry : Input α S)
    (h : HeaderSite) (vals : List Datum) :=
  ∀ u pre vs ans v a m (ev : Receipt) gas stack x y post,
    Reach lib pick entry h.site.1 u pre vs ans v a →
    Before lib h.site.1 h.ctxPC (enter h.site.1 pre vs) m →
    Loop.Wiring.front h.site.1 h.ctxPC m = some (ev.request.values,ev.taken) →
    Frame lib gas stack h.ctxMethod x ev.taken ev.request.values post ev.answer y →
    tagOrBits (post (.localSlot 0)) = some 0 →
    ev.answer.value = okValue h.ctxTag (.vector vals)

theorem ContextReturned.field
    (returned : ContextReturned lib pick entry h (fields₀.stamps h.main))
    (reached : ReachedTuple lib pick entry h mem bucket taken) :
    ContextField bucket taken fields₀ h := by
  obtain ⟨_,_,_,_,_,_,seen,prior,run,_⟩ := reached
  obtain ⟨_,_,_,_,earlier,start,ops,test,tail⟩ := context_path h prior
  obtain ⟨v,output,branch⟩ := context_success ops test tail run
  obtain ⟨ev,_,gas,stack,post,_,_,_,ready,frame,stored⟩ :=
    child_front (k := h.ctxMethod) (d := h.ctxOutput) start (by cases h <;> decide +kernel)
  have tag : tagOrBits (post (.localSlot 0)) = some 0 := by
    rw [←preserved_tag frame.returned,←stored,output]
    rfl
  have exactValue := returned _ _ _ _ _ _ _ _ _ _ _ _ _ seen earlier ready frame tag
  have eq := output.symm.trans (stored.trans exactValue)
  cases eq
  exact context_slot (context_staged tail run branch)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
