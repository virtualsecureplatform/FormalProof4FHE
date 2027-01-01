module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshWorkerCapture

@[expose] public section
/-! Recover a callback's mutable receiver and prove that the private return preserves the closure. -/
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
variable {wkr : Nat} {val : Datum} {off len tag cell transcript : Nat}
    {tail : List Datum} {pcs : List Nat} {origin : Heap}
variable {srcPC target : Nat}
def workerLoan (i j srcPC off len d target : Nat) (pcs : List Nat) :=
  between i j srcPC pcs [1,d] (workerPrior i) &&
  (source i srcPC).any (fun b => b.body.all (operation [1])) &&
  apart i srcPC off len 1 d && moveArg i j 0 d && nestedAt [1] i j target

theorem Storage.worker_loan (safe : Storage lib) (active : worker i)
    (prior : Before lib i j origin mem) (step : Transition lib i j mem after)
    (h : HoldsClosure tag cell transcript tail mem)
    (static : workerLoan i j srcPC off len d target pcs = true)
    (loans : paths target = [.arg 0])
    (read : ∀ m, HoldsClosure tag cell transcript tail m →
      readPart i srcPC off len d m = some (allocated transcript)) :
    Saved [1] cell mem after := by
  simp only [workerLoan,Bool.and_eq_true] at static
  obtain ⟨⟨⟨⟨region,first⟩,copy⟩,move⟩,call⟩ := static
  obtain ⟨_,_,_,_,_,_,nested⟩ := nested_step step call
  obtain ⟨m₀,m₁,ops,held,last⟩ := safe.between_calls prior nested.args.ops region
  rw [(worker_covered active).2.2] at held
  have before : HoldsClosure tag cell transcript tail m₀ :=
    h.backward ((Saved.of_kept _ (ops.kept first)).trans
      (Saved.of_shield _ (held.thin (by simp))))
  have loan := before.copy ops copy read
  have receiver := (last.slot_eq (d := d) (by simp)).trans
    ((held.slot (d := d) (by simp)).trans loan)
  exact nested.one loans ((nested.args.moved 0 d move).trans (congrArg some receiver)) h.separate

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
