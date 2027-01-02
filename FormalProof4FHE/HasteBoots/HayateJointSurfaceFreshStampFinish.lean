module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshStampTick

@[expose] public section
/-! Prove ordered digest collection for every terminating parameter_contexts frame, including empty slices. -/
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

open HayateRustUllbcRelocate (pop pop_push value_inverse)

theorem StampMethods.finish {mem : Heap} {i : Nat} (installed : StampMethods lib)
    (safe : Loop.Wiring.Prelude.ReadOnly lib)
    (run : Finishes lib 46 post (some 9) mem)
    (cursor : StampCursor mem addr ts i) :
    post (.localSlot 0) = okValue 300 (.vector (ts.map stampCell)) := by
  by_cases more : i < ts.length
  · obtain ⟨_,next,live⟩ := installed.tick safe run cursor more
    exact installed.finish safe next live
  have done := Nat.le_antisymm cursor.count (Nat.le_of_not_gt more)
  exact installed.exhausted run (done ▸ cursor)
termination_by ts.length - i
decreasing_by omega

theorem stamp_fixed_vector (ren : Root → Root) (ts : List Digest) :
    value ren (.vector (ts.map stampCell)) = .vector (ts.map stampCell) := by
  rw [value,map_eq,List.map_map]
  simp only [Function.comp_def,stamp_fixed]

theorem stamp_reply (frame : Frame lib fuel depth i x mem xs post ans y)
    (result : post (.localSlot 0) = okValue n (.vector (ts.map stampCell))) :
    ans.value = okValue n (.vector (ts.map stampCell)) := by
  have sent := present (reply_iff.mp frame.returned).1
  rw [←value_inverse push pop pop_push ans.value,←sent,result,okValue,value,map_eq,
    List.map_cons,stamp_fixed_vector]
  rfl

theorem StampMethods.result (installed : StampMethods lib)
    (safe : Loop.Wiring.Prelude.ReadOnly lib)
    (frame : Frame lib fuel depth 46 x mem xs post ans y)
    (input₀ : enter 46 mem xs (.localSlot 1) = .pointer addr (some ts.length))
    (slice : StampSlice (enter 46 mem xs) addr ts) :
    ans.value = okValue 300 (.vector (ts.map stampCell)) := by
  obtain ⟨_,loop,init⟩ := installed.seed (Frame.finishes frame) input₀ slice
  exact stamp_reply frame (installed.finish safe loop init)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
