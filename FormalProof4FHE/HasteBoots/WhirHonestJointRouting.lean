module
public import FormalProof4FHE.HasteBoots.WhirHonestJointPrice
import all FormalProof4FHE.HasteBoots.WhirHonestStreamCases
import all FormalProof4FHE.HasteBoots.WhirHonestStreamCache

@[expose] public section
/-! Pack only the checked collector, retaining every prover command on the shared history. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestJointRouting
open InputIndexedOracle NativeTranscript MeasureTheory
open OracleProgram (Program)
open WhirHonestStreamDesign (Request prepare fits)
open WhirHonestStreamProfile
open WhirHonestStreamRouting (room failure)
open WhirHonestStreamCache (packed)
open WhirHonestAdaptivePlan (value cost result charge)
open WhirHonestScalarScope (Fresh)
open WhirFixedAssignment (compiled)
open WhirLifetimeSearch (path)
open scoped Classical
noncomputable section

variable {X : Type} (p : Program X) (route : X → Request) (r : Profile)

private def runner := OracleProgram.bind p fun x => packed (prepare (route x))

private theorem freshRunner (ok : Fresh p r.d) : Fresh (runner p route) r.d := by
  intro w x mem
  unfold runner path WhirMerkleCache.keys at mem
  rw [OracleProgram.run_bind,ObservationReplay.run_bind,List.filterMap_append,List.mem_append] at mem
  exact mem.elim (ok w x) (WhirHonestScalarScope.guarded
    (WhirHonestStreamCache.guarded (prepare (route (value p w)))) w x)

theorem priced (n q : ℕ) (fitsBudget : room n ≤ q) (hq : q ≤ 2^128) (ok : Fresh p r.d) :
    law {w | cost p w ≤ n ∧ profile (route (value p w)).table.design.c = r ∧ failure p route w} ≤
      WhirHonestWideOpening.price r.pow18 q (window r.n) r.n := by
  let _ := r.nz
  by_cases hasChoice : Nonempty (Choice r)
  · let s := Classical.choice hasChoice
    let read := Option.map compiled
    obtain ⟨e,se,he⟩ := WhirHonestAdaptiveClaims.simultaneousFresh r.pow18 r.d r.ctx q
      (window r.n) (runner p route) (WhirHonestStreamCases.select read r s)
      (freshRunner p route r ok) hq
    refine (measure_mono ?_).trans se
    rintro w ⟨small,eq,f,hit,bad⟩
    by_contra out
    obtain ⟨same,le⟩ := fits _ w f hit bad
    obtain ⟨replay,len⟩ := WhirHonestStreamCache.exactReplay _
      (WhirHonestStreamDesign.guarded (route (value p w))) w
    have readEq : read (value (runner p route) w) = some (compiled f) := by
      unfold runner
      rw [result,show value _ w = some f from replay.trans hit]
      rfl
    obtain ⟨short,a,yes,no⟩ := WhirHonestStreamCases.covers read r s _ _ readEq
      (same.trans eq) w bad w bad
    apply no
    refine he w out ?_ a yes
    unfold runner
    rw [charge]
    refine (Nat.add_le_add (Nat.add_le_add small len) short).trans (le_trans ?_ fitsBudget)
    unfold room WhirHonestStreamPrice.cap
    unfold WhirHonestStreamPrice.cap at le
    omega
  · refine (measure_mono (t := ∅) ?_).trans (by rw [measure_empty]; exact zero_le)
    rintro w ⟨_,eq,f,hit,bad⟩
    obtain ⟨s,_⟩ := existsChoice r (compiled f) ((fits _ w f hit bad).1.trans eq) w bad
    exact (hasChoice ⟨s⟩).elim

end
end FormalProof4FHE.HasteBoots.WhirHonestJointRouting
