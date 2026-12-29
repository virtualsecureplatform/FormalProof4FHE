module
public import FormalProof4FHE.HasteBoots.HayateRustSupportCoverage

@[expose] public section
/-!
# Preservation of the destructor call boundary in the release graph
-/
namespace FormalProof4FHE.HasteBoots.HayateRustCleanup

open HayateRustMir HayateRustSource HayateRustSource.Support HayateRustSupportCoverage
open HayateRustSupportGraph (Walk reserved imports)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {i j k : Nat} {d : Node} {bb : Block}
def cleanupName (name : String) := ∃ stem : String, name = stem ++ "::drop_glue"

def isCleanup (k : Nat) := decide (cleanupStart ≤ k)

def clean (node : Node) :=
  node.children.all (·.all isCleanup)

def cleanupBlock (bb : Block) :=
  match bb.endOp with
  | .drop _ => some bb.number
  | _ => none

def cleanupRoute (r : Route) :=
  if isCleanup r.target && r.callbacks.isEmpty then some r.number else none

set_option maxHeartbeats 140000000 in
set_option maxRecDepth 64000 in
theorem checked :
    (graph.drop cleanupStart).all clean = true ∧
    (graph.drop cleanupStart).map Node.symbol = cleanupBases.map (· ++ "::drop_glue") := by
  decide +kernel

set_option maxHeartbeats 220000000 in
set_option maxRecDepth 64000 in
theorem sites : (List.range count).all (fun i =>
    ((methods i).blocks.filterMap cleanupBlock) == ((roots i).filterMap cleanupRoute)) = true := by
  decide +kernel
theorem cleanup_node (bound : cleanupStart ≤ k) (loc : graph[k]? = some d) :
    cleanupName d.symbol ∧
    ∀ ts, d.children = some ts → ∀ j ∈ ts, cleanupStart ≤ j := by
  have shifted : (graph.drop cleanupStart)[k - cleanupStart]? = some d := by
    rw [List.getElem?_drop,Nat.add_sub_of_le bound,loc]
  have member := List.mem_of_getElem? shifted
  have present := List.mem_map_of_mem (f := Node.symbol) member
  rw [checked.2] at present
  obtain ⟨stem,_,eq⟩ := List.mem_map.mp present
  refine ⟨⟨stem,eq.symm⟩,?_⟩
  intro ts h j mem
  have tail := List.all_eq_true.mp checked.1 d member
  unfold clean at tail
  rw [h] at tail
  exact of_decide_eq_true (List.all_eq_true.mp (show ts.all isCleanup = true from tail) j mem)

theorem cleanup_walk (walk : Walk i j) (start : cleanupStart ≤ i) : cleanupStart ≤ j := by
  induction walk with
  | refl => exact start
  | step _ loc out edge ih => exact (cleanup_node ih loc).2 _ out _ edge
/-- A direct drop and every transitively called destructor stay in
    the cleanup part of the graph, even for array and slice glue. -/
theorem cleanup (top : i < count) (member : bb ∈ (methods i).blocks)
    (term : bb.endOp = .drop k) :
    ∃ r ∈ roots i, r.number = bb.number ∧ r.callbacks = [] ∧
      ∀ node, Reaches r node → cleanupName node.symbol ∧
        node.symbol ∉ reserved ∧ (node.children = none →
          (node.symbol,node.instances) ∈ imports) := by
  have blocks := List.all_eq_true.mp sites _ (List.mem_range.mpr top)
  have hit : bb.number ∈ (methods i).blocks.filterMap cleanupBlock := by
    exact List.mem_filterMap.mpr ⟨bb,member,by simp [cleanupBlock,term]⟩
  rw [beq_iff_eq.mp blocks] at hit
  obtain ⟨r,atRoute,route⟩ := List.mem_filterMap.mp hit
  unfold cleanupRoute at route
  split at route
  · rename_i checkedRoute
    obtain ⟨first,last⟩ := Bool.and_eq_true_iff.mp checkedRoute
    have nil : r.callbacks = [] := List.isEmpty_iff.mp last
    refine ⟨r,atRoute,Option.some.inj route,nil,?_⟩
    intro node path
    have good := safe top atRoute path
    obtain ⟨x,head,y,walk,loc⟩ := path
    rw [nil,List.mem_singleton] at head
    subst x
    exact ⟨(cleanup_node (cleanup_walk walk (of_decide_eq_true first)) loc).1,
      good.1,good.2.2⟩
  · cases route
end
end FormalProof4FHE.HasteBoots.HayateRustCleanup
