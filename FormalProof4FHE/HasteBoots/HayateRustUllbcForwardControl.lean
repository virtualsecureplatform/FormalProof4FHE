module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcForwardFrames

@[expose] public section
/-!
# Recover the mode flag and block width test from the two Rust branches
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcForwardControl

open HayateRustSource
open HayateRustUllbc (BasicBlock Invocation End)
open HayateRustUllbcHeap (Heap Datum)
open HayateRustUllbcLength (targets destination)
open HayateRustUllbcConditions (source source_mem source_number)
open HayateRustUllbcGuards (keeps)
open HayateRustUllbcSeparate (preserved)
open HayateRustUllbcGuardTail (SafeDrop)
open HayateRustUllbcDigestReturns (ready preserves unchanged at_method)
open HayateRustUllbcReplay (completed)
open HayateRustUllbcDriver (Handler Receipt call block Next)
open HayateRustUllbcExit (checked Dispose leave)
open HayateRustUllbcPhases (instructions phases Phase)
open HayateRustUllbcTableState (noTrailer)
open HayateRustReturnValues (target)
open HayateRustMir (SiteRef Instruction Poll)
open HayateRustUllbcForwardSites
open HayateRustUllbcForwardTransfer (checked_sites)
open HayateRustUllbcHeap (Address Root)
open HayateRustUllbcMirror (enter Mirror mirror)
open HayateRustUllbcRelocate (push address value)
open HayateRustUllbcStore (replace)
open HayateRustUllbcCallbackFrame (overwrite)
open HayateRustUllbcRvalue (step)
open HayateRustUllbcExit (branch)
open HayateRustUllbcBranchReads (Agrees read_slot)
open HayateRustUllbcCapture (collect capture captured Segment Write)
open HayateRustUllbcBlock (beforeExit tick)
open HayateRustUllbcCall (Service Request prepare)
open HayateRustUllbcSchedule (clear)
open HayateRustUllbcForwardFrames (raw plain Held args branches)
open HayateRustUllbcLeafTests (matches_slot)
open HayateRustMir (Register)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {S : Type} {i j k n d u g z : Nat} {bb : BasicBlock} {inv : Invocation}
    {s t : S} {mem post after out : Heap} {r : Next S} {pc : Option Nat}
    {cleanup : Dispose} {h : Handler S} {ref job : SiteRef} {ph : Phase}
    {how : Poll} {op : Instruction} {name : String}
variable {base init cur : Heap} {xs : List Datum} {p q : Address} {mode size idx len : Nat}
    {v : Datum} {lib : Service} {seg : Segment} {req : Request} {writes : List Write}
variable {last : Heap} {reg tags : Register} {e : End}
theorem mode_read (held : Held base mem tableBlock.id (args mode p idx size q len))
    (ran : collect lib (phases tableBlock.id (raw tableBlock.id 0)) mem = some (writes,last)) :
    beforeExit tableBlock.id (raw tableBlock.id 0) last (.localSlot 6) = .bits mode := by
  have a : mem (.localSlot 1) = .bits mode := held.one
  rw [← overwrite a] at ran
  have h := congrArg (fun z => z.map fun u =>
    beforeExit tableBlock.id (raw tableBlock.id 0) u.2 (.localSlot 6)) ran
  exact (Option.some.inj h).symm

def unitSize (n : Nat) :=
  (HayateRustWordEval.apply (BitVec.ofNat 64 n) (BitVec.ofNat 64 1) .eq).toNat

theorem unit_eq (lt : size < 2 ^ 64) : unitSize size = (size == 1).toNat := by
  unfold unitSize
  rw [HayateRustWordEval.apply,HayateRustWordEval.flag_eq]
  congr 1
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq,beq_iff_eq]
  constructor
  · intro eq
    have h := congrArg BitVec.toNat eq
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt lt] at h
    exact h
  rintro rfl
  rfl

theorem width_read (held : Held base mem tableBlock.id (args mode p idx size q len))
    (ran : collect lib (phases tableBlock.id (raw tableBlock.id 2)) mem = some (writes,last)) :
    beforeExit tableBlock.id (raw tableBlock.id 2) last (.localSlot 10) = .bits (unitSize size) := by
  have a : mem (.localSlot 4) = .bits size := held.four
  rw [← overwrite a] at ran
  have h := congrArg (fun z => z.map fun u =>
    beforeExit tableBlock.id (raw tableBlock.id 2) u.2 (.localSlot 10)) ran
  exact (Option.some.inj h).symm
theorem quiet (sel : Selected i) (ok : plain e = true) : Agrees i mem reg tags e := by
  cases e <;> try first | trivial | contradiction
  intro bad
  rw [unchecked sel] at bad
  contradiction

theorem only_before (sel : Selected i) (hit : source i bb.number = some bb)
    (before : sends i bb (instructions i bb).length = false) :
    HayateRustUllbcForwardFrames.Prefix i bb := by
  apply (branches sel hit).resolve_right
  rintro ⟨sent,_⟩
  rw [before] at sent
  contradiction

theorem after_call (sel : Selected i) (hit : source i bb.number = some bb)
    (sent : sends i bb (instructions i bb).length = true) :
    Agrees i mem reg tags bb.exit := by
  rcases branches sel hit with
    (⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl⟩|⟨rfl,rfl⟩)|⟨_,ok⟩ <;> try contradiction
  exact quiet sel ok

theorem initial (sel : Selected i) : ready i (some 0) = false := by
  rcases cases_of sel with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcForwardControl
