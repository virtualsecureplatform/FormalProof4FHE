module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshVisitorKept

@[expose] public section
/-! Compute the unsigned comparison and the non-wrapping back edge of visit_gates. -/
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
variable {g : Visitor} {total : Nat}
open HayateRustUllbcEval (tagOrBits)
open Loop renaming Word → RegisterWord
theorem Visitor.zero (tr : Transition lib g.method 2 mem after) : RegisterWord after 7 0 := by
  refine ⟨tr.observed ?_,by decide⟩
  intro x fuel depth
  cases g <;> rfl

def Visitor.bump (n : Nat) :=
  (BitVec.ofNat 64 n + BitVec.ofNat 64 1).toNat

theorem Visitor.bump_eq (size : n + 1 < 2 ^ 64) : bump n = n + 1 := by
  have fits : n < 2 ^ 64 := by omega
  simp only [bump,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fits,
    Nat.mod_eq_of_lt (show 1 < 2^64 by decide),Nat.mod_eq_of_lt size]

theorem Visitor.increment (tr : Transition lib g.method 17 mem after)
    (h : RegisterWord mem 7 n) (size : n + 1 < 2 ^ 64) : RegisterWord after 7 (n + 1) := by
  refine ⟨tr.observed ?_,size⟩
  intro x fuel depth
  rw [←bump_eq size,←h.store]
  cases g <;> rfl

def Visitor.ltWord (n total : Nat) :=
  (HayateRustWordEval.flag (decide ((BitVec.ofNat 64 n).toNat <
    (BitVec.ofNat 64 total).toNat))).toNat

theorem Visitor.test (valid : p.Valid (handler lib fuel depth) lib.cleanup g.method)
    (pos : p.number = 3) (index : RegisterWord p.mem 7 n)
    (bound : RegisterWord p.mem 1 total) :
    p.next = some (if n < total then 4 else 5) := by
  have computed : readPart g.method 3 0 6 8 p.mem = some (.bits (ltWord n total)) := by
    rw [←index.store,←bound.store]
    cases g <;> rfl
  have size : (source g.method 3).any (fun b => b.body.length == 6 && quiet b.exit) =
      true := by cases g <;> rfl
  rw [←pos,valid.hit,Option.any_some,Bool.and_eq_true,beq_iff_eq] at size
  have whole : p.raw.body.take 6 = p.raw.body := List.take_of_length_le (Nat.le_of_eq size.1)
  simp only [readPart,←pos,valid.hit,Option.bind_eq_bind,Option.bind_some,List.drop_zero,
    whole,valid.localRun,pure,Option.some.injEq] at computed
  have live := (congrFun (Loop.quiet_frame valid.called size.2) (.localSlot 8)).trans computed
  simp only [ltWord,BitVec.toNat_ofNat,Nat.mod_eq_of_lt index.2,Nat.mod_eq_of_lt bound.2] at live
  apply next_block valid pos
  rw [←overwrite live]
  by_cases less : n < total
  · rw [ite_eq_left less,decide_eq_true less]
    cases g <;> rfl
  rw [ite_eq_right less,decide_eq_false less]
  cases g <;> rfl

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
