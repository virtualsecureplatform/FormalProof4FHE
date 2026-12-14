module
public import FormalProof4FHE.HasteBoots.WhirHistorySchedule

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirScalarEvidence
open InputIndexedOracle NativeTranscript
open ObservationReplay (Agrees Matches footprint same_of_agrees)
open WhirHistoryView (Visible Recorded)
open WhirSharedMachine (shared)
open WhirPriorScalars (Request scan stable scan_replay)
open WhirTotalView (bad ready view)
open NativeRootMessage (Digest)
noncomputable section

variable {n : ℕ} (pr : Digest) (xs : Input) (plan : Fin n → Request) (log : List Observation)

theorem mapped {v : World} (h : Agrees (shared v) log) :
    Agrees v (log.map WhirSharedMachine.view) := by
  intro o mem
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp mem
  have m := h p hp
  cases p with
  | start _ => trivial
  | output _ _ _ => exact m
  | hash x d =>
    change List.ofFn (block v x 0 64) = d at m
    change bytes v x 0 d.length = d
    rw [← m,List.length_ofFn]
    rfl

/-- Only collector reads are needed. The receipt hash and the original
division of the stream into oracle requests may both be absent. -/
def Covered (u : World) :=
  Agrees (shared u) log ∧ ∃ N, ∀ f ≥ N,
    footprint (scan pr f xs plan u).run.2 ⊆ footprint (log.map WhirSharedMachine.view)

def Evidence (u : World) := Recorded pr xs plan log u ∨ Covered pr xs plan log u

theorem visible {u : World} (good : u ∉ bad) (h : Evidence pr xs plan log u) :
    Visible pr xs plan log u := by
  rcases h with actual|⟨truth,N,sub⟩
  · exact WhirHistoryView.visible pr xs plan log good actual
  intro v hv
  obtain ⟨i,hi⟩ := stable pr xs plan u _ (ready _ _ _ _ good)
  obtain ⟨j,hj⟩ := stable pr xs plan v _ (ready _ _ _ _ hv.1)
  let f := max N (max i j)
  have same := same_of_agrees u v _ (mapped log truth) (mapped log hv.2)
  have eq := ObservationReplay.replay_of_same (scan_replay pr f xs plan) u v
    (fun c hc => same c (sub f (le_max_left _ _) hc))
  rw [← hi f (le_max_of_le_right (le_max_left _ _)),
      ← hj f (le_max_of_le_right (le_max_right _ _)),eq]

end
end FormalProof4FHE.HasteBoots.WhirScalarEvidence
