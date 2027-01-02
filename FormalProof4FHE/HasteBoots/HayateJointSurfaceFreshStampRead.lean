module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshStampReceiver

@[expose] public section
/-! Recover one context digest from its PCS record and keep the vector loan live. -/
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

theorem stamp_value (ok : stampRead mem xs = some val)
    (arg : xs[0]? = some (.pointer ptr none))
    (read : (stampAddr ptr).load mem = some (stampCell c)) :
    val = okValue 279 (stampCell c) := by
  unfold stampRead at ok
  split at ok <;> try contradiction
  cases arg
  rw [read,Option.map_some,Option.some.injEq] at ok
  exact ok.symm

theorem StampMethods.read (installed : StampMethods lib)
    (step : Transition lib 46 12 mem after)
    (stored : StampSlice mem addr ts) (hit : ts[i]? = some c)
    (item : mem (.localSlot 8) = stampItem addr i) :
    SavedSlots [2,7] mem after ∧ after (.localSlot 14) = localPointer 2 ∧
      after (.localSlot 17) = okValue 279 (stampCell c) := by
  obtain ⟨ptr,out,loan,stamp⟩ := stored.2 i c hit
  obtain ⟨p,_,_,valid,here,rfl,rfl⟩ := step
  obtain ⟨ev,read,put⟩ := read_only_call installed.context valid here (d := 17) (fn := 287) rfl
  obtain ⟨mid,ready⟩ := prepared_at valid here read.event
  have held := ready.saved [2,7] rfl
  have called := valid.called
  rw [read.event] at called
  obtain ⟨⟨_,_,term⟩,call⟩ := called.visible
  have check : (source 46 12).any (fun bb => match bb.exit with
    | .call inv .. => staticTarget inv.func && inv.args.all (allowed [14])
    | _ => false) = true := rfl
  have at₀ := valid.hit
  rw [here] at at₀
  simp only [at₀,Option.any_some,term,Bool.and_eq_true] at check
  obtain ⟨args,live⟩ := fixed_args at₀ term valid.localRun call.prepared check.1 check.2
  refine ⟨put.symm ▸ held.write _ (by decide),?_,read.stored.trans ?_⟩
  · rw [put,away (by decide),live.slot_eq List.mem_cons_self]
    exact args.ops.set (idx := 4) (len := 1) rfl (fun _ => rfl)
  exact stamp_value read.value
    ((ready.moved 0 18 rfl).trans (congrArg some
      (stamp_receiver ready.ops item stored.1 loan)))
    ((held.load (a₀ := stampAddr ptr) out).trans stamp)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
