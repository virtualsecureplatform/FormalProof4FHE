module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshVisitorTuple

@[expose] public section
/-! Track the number of completed callback invocations at every possible program point. -/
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
inductive Visitor.Status (g : Visitor) (total transcript : Nat) (tail : List Datum)
    (pc : Option Nat) (mem : Heap) : Nat → Prop
  | start : pc = some 0 → g.Loaded total transcript tail mem → Status g total transcript tail pc mem 0
  | zero : pc = some 2 → g.Loaded total transcript tail mem → Status g total transcript tail pc mem 0
  | test {n : Nat} : pc = some 3 → g.Loaded total transcript tail mem →
      RegisterWord mem 7 n → n ≤ total → Status g total transcript tail pc mem n
  | visit {n : Nat} : pc = some 4 → g.Loaded total transcript tail mem →
      RegisterWord mem 7 n → n < total → Status g total transcript tail pc mem n
  | commit {n : Nat} : pc ∈ [some 7,some 10,some 11,some 15] → g.Loaded total transcript tail mem →
      RegisterWord mem 7 n → n < total → Status g total transcript tail pc mem (n+1)
  | bump {n : Nat} : pc = some 17 → g.Loaded total transcript tail mem →
      RegisterWord mem 7 n → n < total → Status g total transcript tail pc mem (n+1)
  | complete : pc = some 5 → Status g total transcript tail pc mem total
  | reject {n : Nat} : pc = some 12 ∨ pc = some 13 → Status g total transcript tail pc mem n
  | cleanup {n : Nat} : pc = some 16 ∨ pc = some 18 → tagOrBits (mem (.localSlot 0)) = some 1 →
      Status g total transcript tail pc mem n
  | failed {n : Nat} : pc = some 19 → tagOrBits (mem (.localSlot 0)) = some 1 →
      Status g total transcript tail pc mem n
  | done : pc = none → Status g total transcript tail pc mem total

theorem Visitor.Status.end_count (st : g.Status total transcript tail none mem n) :
    n = total := by
  cases st <;> simp_all

theorem Visitor.Status.entering (st : g.Status total transcript tail (some 4) mem n) :
    g.Loaded total transcript tail mem ∧ RegisterWord mem 7 n ∧ n < total := by
  cases st <;> simp_all

def Visitor.countAfter (j n : Nat) := if j = 4 then n + 1 else n

theorem Visitor.after_commit (here : j ∈ [7,10,11,15])
    (next : pc ∈ edges j)
    (h : g.Loaded total transcript tail mem)
    (index : RegisterWord mem 7 n) (lt : n < total) :
    g.Status total transcript tail pc mem (countAfter j (n+1)) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at here
  rcases here with rfl | rfl | rfl | rfl
  · exact .commit (by rw [List.mem_singleton.mp (show pc ∈ [some 10] from next)]; decide) h index lt
  · simp only [edges,List.mem_cons,List.not_mem_nil,or_false] at next
    rcases next with eq | bad
    · exact .commit (by rw [eq]; decide) h index lt
    exact .reject bad
  · exact .commit (by rw [List.mem_singleton.mp (show pc ∈ [some 15] from next)]; decide) h index lt
  exact .bump (List.mem_singleton.mp next) h index lt

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
