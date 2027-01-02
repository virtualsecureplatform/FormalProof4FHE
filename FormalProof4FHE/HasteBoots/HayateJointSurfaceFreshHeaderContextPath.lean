module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshHeaderAtomsCells

@[expose] public section
/-! Trace control flow from each private context routine to its serializer. -/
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

def HeaderSite.ctxPC : HeaderSite → Nat
  | .direct => 88
  | .fused => 92
  | .prefixed => 136
  | .single => 24
  | .batched => 96

def HeaderSite.ctxOps : HeaderSite → List Nat
  | .direct => [93]
  | .fused => [96]
  | .prefixed => [142]
  | .single => [29,30]
  | .batched => [98,100]

def HeaderSite.ctxTest : HeaderSite → Nat
  | .direct => 97
  | .fused => 101
  | .prefixed => 146
  | .single => 31
  | .batched => 102

def HeaderSite.ctxTail : HeaderSite → List Nat
  | .direct => []
  | .fused => []
  | .prefixed => []
  | .single => [32]
  | .batched => [104]

def HeaderSite.ctxOutput : HeaderSite → Nat
  | .direct => 112
  | .fused => 160
  | .prefixed => 181
  | .single => 37
  | .batched => 204

def HeaderSite.ctxSlot : HeaderSite → Nat
  | .direct => 110
  | .fused => 158
  | .prefixed => 179
  | .single => 61
  | .batched => 230

def HeaderSite.main : HeaderSite → Bool
  | .direct | .fused | .prefixed => true
  | .single | .batched => false

def HeaderSite.ctxMethod (h : HeaderSite) := if h.main then 41 else 46
def HeaderSite.ctxTag (h : HeaderSite) := if h.main then 134 else 300
def HeaderSite.ctxFlow (h : HeaderSite) := if h.main then 133 else 643

theorem context_path (h : HeaderSite) (before : Before lib h.site.1 h.site.2 origin mem) :
    ∃ m m₁ m₂ m₃, Before lib h.site.1 h.ctxPC origin m ∧
      Transition lib h.site.1 h.ctxPC m m₁ ∧ Walk lib h.site.1 h.ctxOps m₁ m₂ ∧
      Transition lib h.site.1 h.ctxTest m₂ m₃ ∧ Walk lib h.site.1 h.ctxTail m₃ mem := by
  obtain ⟨m,prior,path⟩ := before.segment (srcPC := h.ctxPC)
    (pcs := h.ctxPC :: (h.ctxOps ++ h.ctxTest :: h.ctxTail))
    (header_unique _ (by cases h <;> decide)) (by cases h <;> decide)
    (by cases h <;> rfl)
  obtain ⟨_,start,rest⟩ := path.uncons
  obtain ⟨_,ops,last⟩ := rest.split
  obtain ⟨_,test,tail⟩ := last.uncons
  exact ⟨_,_,_,_,prior,start,ops,test,tail⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
