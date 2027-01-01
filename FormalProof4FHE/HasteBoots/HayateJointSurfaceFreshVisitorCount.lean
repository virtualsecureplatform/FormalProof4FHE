module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshVisitorAdvance

@[expose] public section
/-! Count and index actual callback passages in chronological order, including the empty loop. -/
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
def Visitor.turns (ps : List (Passage S)) := ps.filter (fun p => p.number == 4)

structure Visitor.Turn (g : Visitor) (total transcript : Nat) (tail : List Datum)
    (n : Nat) (p : Passage S) : Prop where
  site : p.number = 4
  ready : g.Loaded total transcript tail p.mem
  index : RegisterWord p.mem 7 n
  bound : n < total

def Visitor.Enumerates (g : Visitor) (total transcript : Nat) (tail : List Datum)
    (n : Nat) (ps : List (Passage S)) :=
  n + (turns ps).length = total ∧
  ∀ k p, (turns ps)[k]? = some p → g.Turn total transcript tail (n+k) p

theorem Visitor.enumerate (safe : Storage lib)
    (run : Execution (handler lib fuel depth) lib.cleanup g.method post y pc mem x ps)
    (ret : passed g.method post) (st : g.Status total transcript tail pc mem n) :
    g.Enumerates total transcript tail n ps := by
  induction run generalizing n with
  | done =>
    have eq := st.end_count
    simp [Enumerates,turns,eq]
  | @cons p ps valid rest ih =>
    have returns (last : p.next = none) : passed g.method p.after := by
      rw [←(rest.end_state last).1]
      exact ret
    specialize ih (st.advance safe valid returns)
    by_cases site : p.number = 4
    · have enter := st
      rw [site] at enter
      obtain ⟨ready,index,lt⟩ := enter.entering
      rw [countAfter,ite_eq_left site] at ih
      have split : turns (p::ps) = p :: turns ps := by simp [turns,site]
      unfold Enumerates
      rw [split,List.length_cons]
      obtain ⟨size,gates⟩ := ih
      refine ⟨by omega,?_⟩
      rintro (_|k) q hit
      · rw [List.getElem?_cons_zero] at hit
        cases hit
        exact ⟨site,ready,index,lt⟩
      rw [List.getElem?_cons_succ] at hit
      rw [show n+k.succ = n+1+k by omega]
      exact gates k q hit
    have split : turns (p::ps) = turns ps := by simp [turns,site]
    rw [countAfter,ite_eq_right site] at ih
    unfold Enumerates
    rw [split]
    exact ih

theorem Visitor.count_turns (safe : Storage lib)
    (run : Execution (handler lib fuel depth) lib.cleanup g.method post y (some 0) mem x ps)
    (ret : passed g.method post) (loaded : g.Loaded total transcript tail mem) :
    (turns ps).length = total ∧
    ∀ k p, (turns ps)[k]? = some p → g.Turn total transcript tail k p := by
  simpa only [Enumerates,Nat.zero_add] using enumerate safe run ret (.start rfl loaded)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
