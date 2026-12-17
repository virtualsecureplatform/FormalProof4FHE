module
public import FormalProof4FHE.HasteBoots.WhirHonestStreamContactBase
import all FormalProof4FHE.HasteBoots.WhirHonestStreamSplitProgram

@[expose] public section
/-! Prune only scalar queries, preserving every realized path with no scalar read. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestJointReplay
open InputIndexedOracle NativeTranscript
open OracleProgram (Program)
open WhirHonestAdaptivePlan (value cost)
open WhirLifetimeSearch (path member on_path)
open WhirLogSelection (Trace seen chosen)
open WhirHonestStreamDomain (name)
open WhirHonestStreamSplitMass (mix)
open WhirHonestStreamSplitProgram (freeze retained replay)
open WhirMerkleCache (keys keyOf)
open WhirHonestScalarScope (Fresh Clear)
open NativeRootMessage (Digest)
open scoped Classical
noncomputable section

variable {X : Type} (pr : Digest) (ref : World) (p : Program X)

theorem fresh : Fresh (freeze (Clear pr) ref p) pr := by
  intro w x h
  unfold path at h
  rw [replay] at h
  obtain ⟨o,mem,eq⟩ := List.mem_filterMap.mp h
  have ok := (List.mem_filter.mp mem).2
  cases o with
  | start => cases eq
  | output | hash =>
    simp only [keyOf] at eq
    split at eq
    · cases Option.some.inj eq
      exact of_decide_eq_true ok
    · cases eq

private theorem observed (t : Trace) (c : Coordinate) (m : c ∈ seen t) : name c ∈ keys t := by
  obtain ⟨o,ho,h⟩ := Finset.mem_biUnion.mp m
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ho)
  refine List.mem_filterMap.mpr ⟨u,hu,?_⟩
  cases u with
  | start => cases (Finset.notMem_empty _ h)
  | output x off l | hash x l =>
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    have pos : 0 < l.length := Nat.zero_lt_of_lt (Finset.mem_range.mp hi)
    simp only [keyOf,ite_eq_left pos]
    rfl

def untouched (w : World) := ∀ x ∈ keys (path p w), Clear pr x

theorem preserve (w : World) (ok : untouched pr p w) :
    value (freeze (Clear pr) ref p) w = value p w ∧ cost (freeze (Clear pr) ref p) w ≤ cost p w := by
  have eq : path p (mix (Clear pr) ref w) = path p w := by
    apply (on_path p _ (member p w) _).mp
    intro c h
    have yes := ok _ (observed _ _ h)
    exact (show mix (Clear pr) ref w c = w c from ite_eq_left yes).trans
      (((on_path p _ (member p w) w).mpr rfl) c h)
  have same : value p (mix (Clear pr) ref w) = value p w := by
    have h := congrArg (chosen p) eq
    rw [WhirLifetimeSearch.value,WhirLifetimeSearch.value] at h
    exact h
  change _ ∧ (path _ _).length ≤ (path _ _).length
  unfold value path
  rw [replay]
  exact ⟨same,(List.length_filter_le _ _).trans (le_of_eq (congrArg List.length eq))⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestJointReplay
