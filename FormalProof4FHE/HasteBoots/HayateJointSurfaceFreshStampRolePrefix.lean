module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshStampRoleSetup

@[expose] public section
/-! Execute the primary context prefix, including all four checked profile array indices. -/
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
variable {ids : Fin 4 → Digest} {ord : List (Fin 4)} {solo pre : Bool}
    {m₀ : Heap} {startPC : Nat}

def stageMoves (lib : Imports S) (pc : Nat) (m : Heap) := resultMem lib.cleanup 41 pc m

def stageInputs (lib : Imports S) (mem : Heap) :=
  stageMoves lib 6 (stageMoves lib 4 (stageMoves lib 2 (stageMoves lib 0 mem)))

def stampFrame (n : Nat) (r : Datum) (ptr : Addr) (slot : Nat) (mem : Heap) :=
  replace (replace mem (.allocation n) (parameterRecord ptr)) (.localSlot slot) r

theorem stamp_frame
    (arg : mem (.localSlot d) = r) (cell : mem (.allocation n) = parameterRecord ptr) :
    stampFrame n r ptr d mem = mem := by
  have eq : replace mem (.allocation n) (parameterRecord ptr) = mem := by
    funext loc
    by_cases same : loc = .allocation n
    · subst loc
      exact (root_eq ..).trans cell.symm
    exact away same
  rw [stampFrame,eq,overwrite arg]

set_option maxHeartbeats 28000000 in
set_option maxRecDepth 94000 in
theorem stage_prefix (done : Finishes lib 41 post (some 0) mem)
    (arg : mem (.localSlot 1) = parameterRef 205)
    (cell : mem (.allocation 205) = parameterRecord ptr) :
    Finishes lib 41 post (some 8) (stageInputs lib mem) ∧
      SavedSlots [] mem (stageInputs lib mem) := by
  rw [←stamp_frame arg cell] at done ⊢
  have two := done.plain (pc := some 2) rfl rfl
  have four := two.plain (pc := some 4) rfl rfl
  have six := four.plain (pc := some 6) rfl rfl
  exact ⟨six.plain rfl rfl,fun _ => rfl,fun _ => rfl,rfl⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
