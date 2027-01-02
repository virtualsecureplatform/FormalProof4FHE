module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshStampAdvance

@[expose] public section
/-! Follow the slice element through the two references used by the PCS receiver. -/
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

open HayateRustUllbc (Place)
open HayateRustUllbcMove (take)
open HayateRustUllbcHeap (operand)

theorem stamp_borrow {place : Place} {tmp ty ty' : Nat}
    (read : HayateRustUllbcHeap.read mem place = some (.pointer ptr none)) :
    localSteps (copyBorrow place tmp ty d ty') mem =
      some (replace (replace mem (.localSlot tmp) (.pointer ptr none))
        (.localSlot d) (.pointer ptr none)) := by
  let m := replace mem (.localSlot tmp) (.pointer ptr none)
  have head : MachineCode.step mem (.assign (.slot tmp ty) (.use (.copy place) false)) =
      some m := by
    simp only [MachineCode.step,MachineCode.evaluate,take,operand,read,
      Option.bind_eq_bind,Option.bind_some]
    rfl
  have loan : MachineCode.step m
      (.assign (.slot d ty') (.ref .shared (.deref (.slot tmp ty) 0) (.lit .unit 603))) =
      some (replace m (.localSlot d) (.pointer ptr none)) := by
    have ref : m (.localSlot tmp) = .pointer ptr none := root_eq ..
    simp only [MachineCode.step,MachineCode.evaluate,HayateRustUllbcRvalue.borrow,
      HayateRustUllbcHeap.address,Addr.load,ref,Option.bind_eq_bind,Option.bind_some]
    rfl
  rw [copyBorrow,localSteps,head,Option.bind_eq_bind,Option.bind_some,localSteps,loan]
  rfl

theorem stamp_receiver (ops : Locals 46 12 mem after)
    (item : mem (.localSlot 8) = stampItem addr i)
    (out : OuterAddr addr)
    (loan : (addr.element i).load mem = some (.pointer ptr none)) :
    after (.localSlot 18) = .pointer ptr none := by
  obtain ⟨b,hit,run⟩ := ops
  obtain ⟨left,prep,tail⟩ := Loop.Wiring.Scratch.splitSteps (n := 9) run
  have saved : SavedSlots [] mem left := by
    apply locals_kept prep
    have check : (source 46 12).any (fun b => (b.body.take 9).all (operation [])) = true := rfl
    rwa [hit,Option.any_some] at check
  have full : Loop.Wiring.Prelude.initialSteps 9 46 12 mem = some left := by
    rw [Loop.Wiring.Prelude.initialSteps,hit,Option.bind_eq_bind,Option.bind_some,prep]
  have arg : left (.localSlot 12) = .pointer (addr.element i) none := by
    have prior : (Loop.Wiring.Prelude.initialSteps 9 46 12 mem).map
        (fun m => m (.localSlot 12)) = some (.pointer (addr.element i) none) := by
      rw [←overwrite item]
      rfl
    rwa [full,Option.map_some,Option.some.injEq] at prior
  let src := Place.deref (.slot 12 27651) 6511
  have read : HayateRustUllbcHeap.read left src = some (.pointer ptr none) := by
    have target : HayateRustUllbcHeap.address left src = some (addr.element i) := by
      rw [←overwrite arg]
      rfl
    rw [HayateRustUllbcHeap.read,target,Option.bind_eq_bind,Option.bind_some]
    exact (saved.load (a₀ := addr.element i) out).trans loan
  have code : (source 46 12).map (fun b => b.body.drop 9) =
      some (copyBorrow src 24 6502 18 6500) := rfl
  rw [hit,Option.map_some,Option.some.injEq] at code
  rw [code,stamp_borrow read,Option.some.injEq] at tail
  exact tail ▸ root_eq ..

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
