module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGateOutputTables

@[expose] public section
/-! Identify all three reborrows of the batched switch arguments. -/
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
open HayateRustUllbcMirror (Mirror)
variable {row obj₀ : Datum} {contents views : List Datum}
variable {mode : ColumnMode} {ref₀ : Datum} {slot₀ : Nat}
open Parents (slice_received vec_received asSlices reborrow Slicing)
variable {sTy rTy mTy tTy : Nat}
def vectorRef (d : Nat) (rows : List Datum) :=
  Datum.pointer (.root (.localSlot d)) (some rows.length)

def endPC (pre : Bool) := if pre then 539 else 389
def bodyPC (pre : Bool) := if pre then 542 else 393

def NestedReady (pre : Bool) (m : Heap) (p : Addr) (g : HeaderData) :=
  ∃ as₀ bs₀,
    m (.localSlot (relayLocal pre 0)) = .vector as₀ ∧ asSlices p 0 g.endpoints = some as₀ ∧
    m (.localSlot (relayLocal pre 5)) = .vector bs₀ ∧
      asSlices (outputAddress pre) 0 g.masks = some bs₀ ∧
    m (.localSlot (relayLocal pre 17)) = vectorRef (relayLocal pre 0) as₀ ∧
    m (.localSlot (relayLocal pre 21)) = vectorRef (relayLocal pre 5) bs₀ ∧
    m (.localSlot (relayLocal pre 26)) = vectorRef (outputSlot pre + 1) g.bodies

set_option maxHeartbeats 14000000 in
theorem PairTables.ready (data : PairTables pre mem ptr fields₀)
    (walk : Walk lib (relayMethod pre) (relayStart pre :: relayRest pre) mem after)
    (host : Foreign lib) (slices : Slicing lib) :
    PairTables pre after ptr fields₀ ∧ NestedReady pre after ptr fields₀ := by
  have held := walk_kept (keep := columnSlots pre) walk host (by cases pre <;> decide +kernel)
  have order : relayRest pre = [endPC pre,bodyPC pre] := by cases pre <;> rfl
  rw [order] at walk
  obtain ⟨_,first,remaining⟩ := walk.uncons
  obtain ⟨_,second,end₀⟩ := remaining.uncons
  have third := end₀.single
  have keepA := retain (keep := columnSlots pre) first host (by cases pre <;> decide +kernel)
  have keepB := retain (keep := columnSlots pre) second host (by cases pre <;> decide +kernel)
  obtain ⟨as₀,acc,eqA⟩ := data.acc
  obtain ⟨bs₀,masks,eqB⟩ := data.masks
  have ax := local_vector (target := relayLocal pre 19) (off := 20) (idx := relayLocal pre 18)
    (decl := 208) first slices acc (by cases pre <;> rfl) (by decide)
    (by cases pre <;> rfl) (by cases pre <;> rfl) (by cases pre <;> rfl)
    (by cases pre <;> rfl) (fun _ => by cases pre <;> rfl) (by cases pre <;> decide +kernel)
  have bx₀ := (keepA.slot_eq (d := relayLocal pre 5) (by simp [columnSlots])).trans masks
  have bx := local_vector (target := relayLocal pre 23) (off := 6) (idx := relayLocal pre 22)
    (decl := 208) second slices bx₀ (by cases pre <;> rfl) (by decide)
    (by cases pre <;> rfl) (by cases pre <;> rfl) (by cases pre <;> rfl)
    (by cases pre <;> rfl) (fun _ => by cases pre <;> rfl) (by cases pre <;> decide +kernel)
  have cx₀ := ((keepA.trans keepB).slot_eq (d := outputSlot pre + 1)
    (by simp [columnSlots])).trans data.inputs.2
  have cx := local_vector (target := relayLocal pre 27) (off := 6) (idx := relayLocal pre 26)
    (decl := 73) third slices cx₀ (by cases pre <;> rfl) (by decide)
    (by cases pre <;> rfl) (by cases pre <;> rfl) (by cases pre <;> rfl)
    (by cases pre <;> rfl) (fun _ => by cases pre <;> rfl) (by cases pre <;> decide +kernel)
  obtain ⟨_,ops,exit⟩ := Parents.transfer (keep := [relayLocal pre 17]) second host
    (by cases pre <;> decide +kernel)
  have av := ops.slice (lo := 0) (dst := relayLocal pre 17)
    (a := if pre then 24427 else 11815) (b := if pre then 108947 else 108753)
    (c := 533) (e := if pre then 24424 else 11812) ax (by cases pre <;> rfl) (by cases pre <;> rfl)
  have more := retain (keep := [relayLocal pre 17]) third host (by cases pre <;> decide +kernel)
  obtain ⟨_,ops',exit'⟩ := Parents.transfer (keep := [relayLocal pre 21]) third host
    (by cases pre <;> decide +kernel)
  have bv := ops'.slice (lo := 0) (dst := relayLocal pre 21)
    (a := if pre then 24436 else 11825) (b := if pre then 108949 else 108755)
    (c := 533) (e := if pre then 24433 else 11822) bx (by cases pre <;> rfl) (by cases pre <;> rfl)
  exact ⟨data.kept held,as₀,bs₀,(held.slot_eq (by simp [columnSlots])).trans acc,eqA,
    (held.slot_eq (by simp [columnSlots])).trans masks,eqB,
    ((exit.trans more).slot_eq List.mem_cons_self).trans av,(exit'.slot_eq List.mem_cons_self).trans bv,cx⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
