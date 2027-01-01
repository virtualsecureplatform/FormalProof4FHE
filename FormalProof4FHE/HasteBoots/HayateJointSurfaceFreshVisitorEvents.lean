module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshVisitorReport

@[expose] public section
/-! Filtering the journal for callback labels gives exactly the visitor passages in order. -/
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
open HayateRustMir (events Tick SiteRef Callee)
open HayateRustFlow (Follows Event)
open HayateRustSimulation (events_append)
open HayateRustCalls (Call)
variable {D α : Type} {mark : D} {labelOf : Passage S → D}
    {ref : SiteRef} {flag : Bool} {a : Call α}
    {pick : Decode α S} {entry : Input α S}
theorem located_note (valid : p.Valid (handler lib fuel depth) lib.cleanup i) (top : i < count)
    (loc : Located i ref.letter j)
    (hit : Tick.call ref flag mark ∈ p.notes i mark) : p.number = j := by
  have info := List.all_eq_true.mp loc p.code (List.mem_of_find?_eq_some valid.project)
  have aligned := (MachineCode.number valid.hit).symm.trans valid.aligned.number
  have tag : label i p.number = some ref := marked valid top hit
  simpa only [←aligned,tag,Option.map_some,bne_self_eq_false,Bool.false_or,beq_iff_eq] using info

def Visitor.marks (es : List (Event D)) :=
  (es.filter (fun e => e.letter == 1)).map Event.data

theorem Visitor.entries (valid : p.Valid (handler lib fuel depth) lib.cleanup g.method)
    (away : p.number ≠ 4) (mark : D) :
    marks (events (p.notes g.method mark)) = [] := by
  rcases sparse_events (valid.sparse g.edges_valid.1 mark) with none | ⟨r,flag,hit,eq⟩
  · rw [none]; rfl
  have ne : r.letter ≠ 1 := by
    intro letter
    apply away
    apply located_note valid g.edges_valid.1 _ hit
    rw [letter]
    cases g <;> decide +kernel
  rw [eq]
  simp [marks,ne]

theorem Visitor.event_order (trace : Execution (handler lib fuel depth) lib.cleanup g.method
    post y pc mem x ps) (labelOf : Passage S → D) :
    marks (events (journal g.method labelOf ps)) = (turns ps).map labelOf := by
  induction trace with
  | done => rfl
  | @cons p ps valid rest ih =>
    rw [journal,List.flatMap_cons,events_append]
    have split (es es' : List (Event D)) : marks (es ++ es') = marks es ++ marks es' := by
      simp [marks]
    rw [split]
    change _ ++ marks (events (journal _ _ ps)) = _
    rw [ih]
    by_cases here : p.number = 4
    · obtain ⟨_,eq⟩ := notes valid here (labelOf p)
      rw [eq]
      simp [marks,turns,here]
    rw [entries valid here,List.nil_append]
    simp [turns,here]

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
