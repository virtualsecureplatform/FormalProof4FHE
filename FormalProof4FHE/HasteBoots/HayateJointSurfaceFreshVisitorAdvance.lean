module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshVisitorTurn

@[expose] public section
/-! Inductive step for every block of a visit_gates path ending in a successful return. -/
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
theorem Visitor.Status.advance (safe : Storage lib)
    (valid : p.Valid (handler lib fuel depth) lib.cleanup g.method)
    (ret : p.next = none → passed g.method p.after)
    (st : g.Status total transcript tail (some p.number) p.mem n) :
    g.Status total transcript tail p.next p.after (countAfter p.number n) := by
  have next := Visitor.edge valid ret
  have tr : Transition lib g.method p.number p.mem p.after := ⟨_,_,_,valid,rfl,rfl,rfl⟩
  cases st with
  | start eq h =>
    rw [Option.some.inj eq] at tr next ⊢
    exact .zero (List.mem_singleton.mp next) (h.next (kept safe tr (by decide)))
  | zero eq h =>
    rw [Option.some.inj eq] at tr next ⊢
    exact .test (List.mem_singleton.mp next) (h.next (kept safe tr (by decide)))
      (Visitor.zero tr) (Nat.zero_le _)
  | @test n eq h word le =>
    have choice := Visitor.test valid (Option.some.inj eq) word h.length
    rw [Option.some.inj eq] at tr ⊢
    by_cases lt : n < total
    · rw [ite_eq_left lt] at choice
      obtain ⟨ready,index⟩ := h.save word (held safe tr (by decide))
      exact .visit choice ready index lt
    rw [ite_eq_right lt] at choice
    rw [show n = total by omega]
    exact .complete choice
  | visit eq h word lt =>
    rw [Option.some.inj eq] at tr next ⊢
    obtain ⟨ready,index⟩ := h.save word (g.carries safe tr h.ref h.fields h.diff)
    have eq : p.next = some 7 := List.mem_singleton.mp next
    exact .commit (by rw [eq]; decide) ready index lt
  | commit here h word lt =>
    have step : p.number ∈ [7,10,11,15] := by simpa using here
    obtain ⟨ready,index⟩ := h.save word (held safe tr (List.mem_cons_of_mem 3 step))
    exact after_commit step next ready index lt
  | bump eq h word lt =>
    rw [Option.some.inj eq] at tr next ⊢
    exact .test (List.mem_singleton.mp next) (h.next (kept safe tr (by decide)))
      (increment tr word (Nat.lt_of_le_of_lt lt h.length.2)) lt
  | complete eq =>
    rw [Option.some.inj eq] at next ⊢
    exact .done (List.mem_singleton.mp next)
  | reject branch =>
    rcases branch with eq | eq <;> rw [Option.some.inj eq] at tr next
    · exact .cleanup (.inl (List.mem_singleton.mp next)) (residual tr)
    cases next
  | cleanup path error =>
    simp only [Option.some.injEq] at path
    rw [←Visitor.cleanup safe tr path] at error
    rcases path with eq | eq <;> rw [eq] at next
    · exact .cleanup (.inr (List.mem_singleton.mp next)) error
    exact .failed (List.mem_singleton.mp next) error
  | failed eq error =>
    rw [Option.some.inj eq] at next
    have success := ret (List.mem_singleton.mp next) g.edges_valid.2.1
    rw [return_slot valid (Option.some.inj eq),error] at success
    contradiction
  | done eq => contradiction

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
