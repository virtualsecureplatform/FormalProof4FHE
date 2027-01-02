module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGateOutputRows

@[expose] public section
/-! The recognized batch and prefix output calls split the statements into two Rust vectors. -/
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
open HayateRustSchedule (branch)
open HayateLocations (Version)
open HayateStatementWords (Gate)
open WhirMultiProof (Raw)
variable {ver : Version} {gs : List (Gate ver)} {a₁ a₂ b₁ b₂ : Datum}
    {os bs : List Datum} {key₀ : HeaderData}
def outputPrior : Nat → Incoming
  | 6 => fun j => if j == 290 then some 286 else none
  | 7 => fun j => if j == 369 then some 364 else none
  | 19 => fun
    | 2 => some 0
    | 4 => some 2
    | 5 => some 4
    | 8 => some 5
    | 12 => some 8
    | 16 => some 12
    | 20 => some 16
    | 23 => some 20
    | 26 => some 23
    | 28 => some 26
    | 30 => some 28
    | _ => none
  | 20 => fun
    | 77 => some 73
    | 80 => some 77
    | 82 => some 80
    | 84 => some 82
    | _ => none
  | _ => fun _ => none

set_option maxRecDepth 108000 in
set_option maxHeartbeats 60000000 in
theorem output_unique (i : Nat) (used : i ∈ [6,7,19,20]) :
    uniqueFrom i (outputPrior i) = true := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl|rfl|rfl|rfl <;> decide +kernel

def splitPC (pre : Bool) := if pre then 364 else 286
def splitDst (pre : Bool) := if pre then 558 else 398
def splitAtPC (pre : Bool) := if pre then 369 else 290
def splitEntry (pre : Bool) := if pre then Entry.general17 else .batch
def splitArg (pre : Bool) := if pre then 559 else 399
def outputSlot (pre : Bool) := if pre then 556 else 396
def outputStart (pre : Bool) := if pre then 519 else 369

structure Splitting (lib : Imports S) : Prop where
  direct : ReadOnlyAt lib 5 76 borrowStatement
  repeated : ∀ pre, ReadOnlyAt lib (relayMethod pre) (splitPC pre)
    (takeOutputs (HayateRustSchedule.branch (splitEntry pre)))

def Paired (pre : Bool) (m : Heap) (g : HeaderData) :=
  m (.localSlot (splitDst pre)) = .tuple [.vector g.masks,.vector g.bodies]

def OutputsAt (pre : Bool) (m : Heap) (g : HeaderData) :=
  m (.localSlot (outputSlot pre)) = .vector g.masks ∧
  m (.localSlot (outputSlot pre + 1)) = .vector g.bodies

theorem ReadyGates.outputs (ready : ReadyGates (splitEntry pre) origin fields₀.statements)
    (data : ProjectedRows (splitEntry pre) fields₀)
    (safe : Storage lib) (host : Parents.Host lib) (service : GatherMethods lib)
    (split : Splitting lib)
    (seen : Before lib (relayMethod pre) (splitAtPC pre) origin mem) :
    Paired pre mem fields₀ := by
  obtain ⟨m,before,walk⟩ := seen.segment (srcPC := splitPC pre) (pcs := [splitPC pre])
    (output_unique _ (by cases pre <;> decide)) (by cases pre <;> decide) (by cases pre <;> rfl)
  obtain ⟨middle,ev,obs⟩ := pure_step (d := splitDst pre) (fn := if pre then 595 else 190)
    walk.single (split.repeated pre) (by cases pre <;> decide +kernel)
  have stored : middle (.localSlot (splitArg pre)) = .vector fields₀.statements := by
    cases pre with
    | false =>
      have found := ReadyGates.fused_outputs ready safe host service before
      refine obs.ops.extract (lo := 12) (len := 1) found rfl ?_
      intro x live
      rw [←overwrite live]
      rfl
    | true =>
      have found := ReadyGates.prefixed_outputs ready safe host service before
      refine obs.ops.extract (lo := 20) (len := 1) found rfl ?_
      intro x live
      rw [←overwrite live]
      rfl
  have moved := (obs.moved 0 (splitArg pre) (by cases pre <;> rfl)).trans (congrArg some stored)
  exact obs.stored.trans (Option.some.inj (obs.answer.symm.trans (data.separate moved)))

theorem Paired.split (found : Paired pre mem fields₀)
    (host : Foreign lib)
    (tr : Transition lib (relayMethod pre) (splitAtPC pre) mem after) :
    OutputsAt pre after fields₀ := by
  obtain ⟨m,body,kept⟩ := Parents.transfer (keep := [outputSlot pre,outputSlot pre + 1])
    tr host (by cases pre <;> decide +kernel)
  unfold Paired at found
  constructor
  · refine (kept.slot_eq List.mem_cons_self).trans ?_
    refine body.extract (lo := 2) (len := 1) found (by cases pre <;> rfl) ?_
    intro x h
    rw [←overwrite h]
    cases pre <;> rfl
  refine (kept.slot_eq (List.mem_cons_of_mem _ List.mem_cons_self)).trans ?_
  refine body.extract (lo := 2) (len := 3) found (by cases pre <;> rfl) ?_
  intro x h
  rw [←overwrite h]
  cases pre <;> rfl

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
