module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGateSourceInputs

@[expose] public section
/-! Follow the entry wrapper’s third argument into rotation without rebuilding the slice. -/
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
def rotationWrapper : Entry → Nat
  | .direct16 => 0
  | .batch => 1
  | .general17 => 4

theorem next_rotation (seen : Reach lib pick entry (role true v) x mem xs ans y a) :
    ∃ x₀ m ys ans₀ y₀ a₀, Reach lib pick entry (rotationWrapper v) x₀ m ys ans₀ y₀ a₀ ∧
      Nested lib (rotationWrapper v) 51 (role true v) (enter (rotationWrapper v) m ys)
        (enter (role true v) mem xs) := by
  obtain ⟨i,j,_,_,_,_,_,_,prev,edge,_,call⟩ :=
    parent_frame seen (by cases entry.api <;> cases v <;> decide)
  have pos : i = rotationWrapper v ∧ j = 51 := by
    have place : (i == rotationWrapper v && j == 51) = true := by cases v <;> exact edge
    simpa using place
  obtain ⟨rfl,rfl⟩ := pos
  exact ⟨_,_,_,_,_,_,prev,call⟩

set_option maxHeartbeats 90000000 in
theorem GateArgument.rotation (input₀ : GateArgument v mem k cells)
    (safe : Foreign lib) (fixed : GatesFixed cells)
    (path : Nested lib (rotationWrapper v) 51 (role true v) mem after) :
    GateArgument v after k cells := by
  obtain ⟨endMem,seen,sent⟩ := path
  have trace : Walk lib (rotationWrapper v) Parents.batchPath mem endMem := by
    cases v
    · exact seen.v16_path
    · exact seen.batch16_path
    exact seen.general_path
  have saved := walk_kept (keep := [3]) trace safe (by cases v <;> decide +kernel)
  obtain ⟨mid,t,ys,body,kept,out,args⟩ := sent.unpack (keep := []) (by cases v <;> rfl)
  obtain ⟨ptr,slot,read⟩ := input₀
  have input := (saved.slot_eq (by decide)).trans slot
  have arg₀ : mid (.localSlot 55) = .pointer ptr (gateReference v k) := by
    cases v with
    | direct16 =>
      refine body.extract (lo := 8) (len := 1) input rfl ?_
      intro m live
      rw [←overwrite live]
      rfl
    | batch =>
      exact body.slice (lo := 8) (a := 981) (b := 958) (c := 533) (e := 2527) input rfl rfl
    | general17 =>
      exact body.slice (lo := 8) (a := 13989) (b := 2641) (c := 533) (e := 13990) input rfl rfl
  have next := (args 2 55 (by cases v <;> rfl)).trans (congrArg (value push) arg₀)
  subst after
  exact GateArgument.mirrored (read t ((saved.thin (by simp)).trans kept))
    (mirror _ _ _) fixed next

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
