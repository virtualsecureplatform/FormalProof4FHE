module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshVisitorIndex

@[expose] public section
/-! Certify all possible normal successors against each compiled visitor. -/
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
def Visitor.edges : Nat → List (Option Nat)
  | 0 => [some 2]
  | 2 | 17 => [some 3]
  | 3 => [some 4,some 5]
  | 4 => [some 7]
  | 5 | 19 => [none]
  | 7 => [some 10]
  | 10 => [some 11,some 12,some 13]
  | 11 => [some 15]
  | 12 => [some 16]
  | 15 => [some 17]
  | 16 => [some 18]
  | 18 => [some 19]
  | _ => []

theorem Visitor.edges_valid (g : Visitor) : g.method < count ∧ MachineCode.checked g.method = true ∧
    (methods g.method).blocks.all (fun b =>
      (Loop.outgoing (methods g.method) b).all
        fun t => ((edges b.number).map nextPC).contains t) = true := by
  cases g <;> decide +kernel

theorem Visitor.edge (valid : p.Valid (handler lib fuel depth) lib.cleanup g.method)
    (ret : p.next = none → passed g.method p.after) :
    p.next ∈ edges p.number := by
  obtain ⟨top,_,all⟩ := g.edges_valid
  have row := List.all_eq_true.mp all p.code (List.mem_of_find?_eq_some valid.project)
  have step := List.all_eq_true.mp row _ (Loop.outgoing_step valid top ret)
  have num := (MachineCode.number valid.hit).symm.trans valid.aligned.number
  rw [←num] at step
  obtain ⟨z,ok,eq⟩ := List.mem_map.mp (List.contains_iff_mem.mp step)
  have same : z = p.next := by
    revert eq
    cases z <;> cases p.next <;> simp [nextPC]
  exact same ▸ ok

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
