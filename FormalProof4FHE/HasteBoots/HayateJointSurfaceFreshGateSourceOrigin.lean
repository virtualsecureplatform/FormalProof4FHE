module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGateSourceOwn

@[expose] public section
/-! Classify every reachable wrapper by its submitted heap and the two possible v17 conversions. -/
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
open HayateRustUllbcMirror (Mirror)
open Parents (atCell)
variable {row obj₀ : Datum} {contents : List Datum}
def GateOrigin (lib : Imports S) (entry : Input α S) (i : Nat) (mem : Heap) :=
  let initial := Port.entered entry.api entry.gates entry.heap
  (31 ≤ i → i ≤ 34 → False) ∧
  (i ≤ 2 → i = entry.api.id ∧ mem = initial) ∧
  (i = 3 → (entry.api = .nand17 ∧ mem = initial) ∨
    (entry.api = .wired17 ∧ Nested lib 2 14 3 initial mem)) ∧
  (i = 4 → ∃ prev, Nested lib 3 12 4 prev mem ∧
    ((entry.api = .nand17 ∧ prev = initial) ∨
     (entry.api = .wired17 ∧ Nested lib 2 14 3 initial prev)))

theorem GateOrigin.initial :
    GateOrigin lib entry entry.api.id (Port.entered entry.api entry.gates entry.heap) := by
  unfold GateOrigin
  cases h : entry.api <;> refine ⟨by decide,fun _ => ⟨rfl,rfl⟩,?_,?_⟩ <;> intro num <;>
    first | contradiction | exact .inl ⟨rfl,rfl⟩

theorem GateOrigin.next (prior : GateOrigin lib entry i mem)
    (edge : Parents.allowed i j k = true) (step : Nested lib i j k mem after) :
    GateOrigin lib entry k after := by
  refine ⟨?_,?_,?_,?_⟩
  · intro lo hi
    interval_cases k <;> contradiction
  · intro low
    interval_cases k <;>
      simp only [Parents.allowed,beq_iff_eq] at edge <;>
      exact (prior.1 (by omega) (by omega)).elim
  · rintro rfl
    simp only [Parents.allowed,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at edge
    rcases edge with ⟨rfl,rfl⟩ | bad
    · obtain ⟨id,rfl⟩ := prior.2.1 (by decide)
      exact .inr ⟨by cases test : entry.api <;> rw [test] at id <;> contradiction,step⟩
    exact (prior.1 (by omega) (by omega)).elim
  rintro rfl
  simp only [Parents.allowed,Bool.and_eq_true,beq_iff_eq] at edge
  obtain ⟨rfl,rfl⟩ := edge
  exact ⟨_,step,prior.2.2.1 rfl⟩

theorem GateOrigin.reach (seen : Reach lib pick entry i x mem xs ans y a) :
    GateOrigin lib entry i (enter i mem xs) :=
  (Parents.invariant (P := GateOrigin lib entry) GateOrigin.initial
    (fun _ _ _ _ _ _ edge call prev => prev.next edge call) seen).2

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
