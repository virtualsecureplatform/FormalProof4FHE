module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcDestinations
public import FormalProof4FHE.HasteBoots.HayateRustWordPositions

@[expose] public section
/-!
# Every live scalar position writes its own direct destination
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcLiveSlots

open HayateRustUllbc HayateRustUllbcHeap HayateRustUllbcPhases
open HayateRustUllbcProjection (assignment statements terminator lower Hook Layout)
open HayateRustUllbcSchedule (schedule Group)
open HayateRustSource (releaseLayout siteHooks)
open HayateRustUllbcWords (kept steps)
open HayateRustMir (Callee Instruction Statement)
open HayateRustWordFlow (calls)
open HayateRustUllbcDestinations (direct nominal offset)
open HayateRustUllbcInput (Input plan)
open HayateRustUllbcConditions (source source_mem)
open HayateRustUllbcAlignment (Aligned)
open HayateRustWordInventory (rows request)
open HayateRustWordPositions (status at_position)
open HayateRustSource (count methods sourceBody)
open HayateRustMir (Block)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {i k d : Nat} {bb : BasicBlock} {inv : Invocation} {ds : List Nat}
    {label : Hook} {abi : Layout} {p : Phase} {st : Step} {b : Block} {op : Input}
theorem no_local (mem : p ∈ ending i bb ds) : p.action ≠ .localStep st := by
  unfold ending at mem
  cases h : bb.exit <;> rw [h] at mem
  case call inv _ _ =>
    have result (f : Callee) (hit : p ∈ invocation ds inv f) : p.action ≠ .localStep st := by
      cases f <;> simp [invocation] at hit <;> first
      | (rcases hit with rfl | rfl <;> simp)
      | (cases hit; simp)
    exact result _ mem
  case ret =>
    cases e : siteHooks i bb.number <;> simp only [e,List.not_mem_nil,List.mem_singleton] at mem <;>
      first | contradiction | cases mem; simp
  all_goals contradiction

theorem step_at (pos : (phases i bb)[k]? = some p) (eq : p.action = .localStep st) :
    (steps bb)[k]? = some st := by
  simp only [phases] at pos
  rw [List.getElem?_append] at pos
  split at pos
  · rw [List.getElem?_map] at pos
    obtain ⟨g,hit,rfl⟩ := Option.map_eq_some_iff.mp pos
    cases eq
    exact HayateRustUllbcSchedule.at_offset hit
  · exact (no_local (List.mem_of_getElem? pos) eq).elim

theorem invoked_at (pos : (phases i bb)[k]? = some p) (eq : p.action = .invoke inv) :
    ∃ j unwind, bb.exit = .call inv j unwind := by
  have mem : inv ∈ (phases i bb).filterMap invoked := List.mem_filterMap.mpr
    ⟨p,List.mem_of_getElem? pos,by simp [invoked,eq]⟩
  rw [HayateRustUllbcPhases.unique] at mem
  cases h : bb.exit <;> rw [h] at mem <;> try contradiction
  simp only [List.mem_singleton] at mem
  subst inv
  exact ⟨_,_,rfl⟩
theorem actual (top : i < count) (hit : bb ∈ (sourceBody i).blocks)
    (input : plan i bb k = some op) (pos : (phases i bb)[k]? = some p)
    (base : nominal p = some d) : direct p = some d := by
  unfold nominal at base
  unfold direct
  cases e : p.action <;> rw [e] at base <;> try contradiction
  case localStep s =>
    rw [plan,step_at pos e] at input
    cases s with
    | assign dst v => cases dst <;> first | contradiction | exact base
    | _ => contradiction
  case invoke inv =>
    obtain ⟨j,u,term⟩ := invoked_at pos e
    obtain ⟨slot,_,valid,_⟩ := HayateRustUllbcSignatures.covered top hit term
    change inv.dest.direct = some d
    change some (inv.dest.base.getD 0) = some d at base
    cases e : inv.dest <;> rw [e] at valid base <;> first | contradiction | exact base
theorem marked (live : (k,true) ∈ rows i b) :
    ∃ d, b.instructions[k]? = some (.put d .any) := by
  have ok := at_position.mp live
  cases rest : b.instructions.drop k with
  | nil => simp [rest,status] at ok
  | cons instr tail =>
    rw [rest,status] at ok
    obtain ⟨d,req,_⟩ := Option.map_eq_some_iff.mp ok
    have first := congrArg List.head? rest
    rw [List.head?_drop,List.head?_cons] at first
    cases instr with
    | put dst rhs =>
      cases rhs <;> first | contradiction | exact ⟨dst,first⟩
    | _ => contradiction

theorem aligned (align : Aligned i bb b) : instructions i bb = b.instructions := by
  have term := HayateRustUllbcAlignment.ending align
  rw [instructions,HayateRustUllbcAlignment.body align,term]
  rfl

theorem covers (top : i < count) (hit : source i b.number = some bb)
    (mem : b ∈ (methods i).blocks) (align : Aligned i bb b) (live : (k,true) ∈ rows i b) :
    ∃ d p, b.instructions[k]? = some (.put d .any) ∧
      (phases i bb)[k]? = some p ∧ direct p = some d := by
  obtain ⟨d,put⟩ := marked live
  obtain ⟨p,pos,base⟩ := offset ((aligned align) ▸ put :
    (instructions i bb)[k]? = some (.put d .any))
  obtain ⟨input,ok⟩ := HayateRustUllbcInventory.covers top mem live
  rw [HayateRustUllbcInventory.fromSite,hit,Option.bind_some] at ok
  exact ⟨d,p,put,pos,actual top (source_mem hit) ok pos base⟩
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcLiveSlots
