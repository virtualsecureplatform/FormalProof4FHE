module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshHeaderContextSource

@[expose] public section
/-! Retain the suffix of an actual terminating execution across calls and selected branches. -/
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

def Finishes (lib : Imports S) (i : Nat) (post : Heap) (pc : Option Nat) (mem : Heap) :=
  ∃ fuel depth x y ps, Execution (handler lib fuel depth) lib.cleanup i post y pc mem x ps

theorem Frame.finishes (frame : Frame lib fuel depth i x mem xs post ans y) :
    Finishes lib i post (some 0) (enter i mem xs) := by
  obtain ⟨path,ran,_⟩ := frame.trace
  exact ⟨_,_,_,_,path,ran⟩

theorem Finishes.end_state (done : Finishes lib i post none mem) : post = mem := by
  obtain ⟨_,_,_,_,_,exec⟩ := done
  exact (exec.end_state rfl).1

theorem Finishes.step (run : Finishes lib i post (some j) mem)
    (next : ∀ m, nextBlock lib i j m = some pc) :
    ∃ after, Transition lib i j mem after ∧ Finishes lib i post pc after := by
  obtain ⟨_,_,_,_,_,exec⟩ := run
  cases exec with
  | @cons p ps valid rest =>
    have target := next_block valid rfl (next _)
    rw [target] at rest
    exact ⟨_,⟨_,_,_,valid,rfl,rfl,rfl⟩,_,_,_,_,_,rest⟩

theorem Finishes.plain (run : Finishes lib i post (some j) mem)
    (no : (source i j).any (fun b => quiet b.exit) = true)
    (next : (plainStep lib.cleanup i j mem).map Prod.fst = some pc) :
    Finishes lib i post pc (resultMem lib.cleanup i j mem) := by
  obtain ⟨_,_,_,_,_,exec⟩ := run
  cases exec with
  | @cons p ps valid rest =>
    simp only [valid.hit,Option.any_some] at no
    have step : plainStep lib.cleanup i p.number p.mem = some (p.next,p.after) := by
      simp only [plainStep,valid.hit,Option.bind_eq_bind,Option.bind_some,no,ite_true,valid.localRun,
        ←quiet_frame valid.called no,valid.leaves]
    rw [step,Option.map_some,Option.some.injEq] at next
    rw [←next,resultMem,step]
    exact ⟨_,_,_,_,_,rest⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
