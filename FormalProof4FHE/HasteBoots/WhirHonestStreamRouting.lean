module
public import FormalProof4FHE.HasteBoots.WhirHonestStreamDesign

@[expose] public section
/-! Adaptive design, public claim and header selection on the same oracle as the verifier. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStreamRouting
open InputIndexedOracle NativeTranscript MeasureTheory
open OracleProgram (Program run)
open WhirHonestStreamProfile
open WhirHonestStreamDesign (Request prepare audit fits guarded)
open WhirHonestStreamCache (keys)
open WhirHonestStreamScalar (Bound)
open WhirHonestLocalScope (clean)
open WhirHonestNonceScope (Guarded)
open WhirHonestAdaptivePlan (value result)
open WhirHonestSelectedVerifier (incorrect)
open WhirAcceptTransfer (event)
open WhirFixedAssignment (Fixed compiled)
open WhirPbsRelation (inconsistent)
open WhirLifetimeSearch (path)
noncomputable section

variable {X : Type} (p : Program X) (route : X → Request) (r : Profile)

def eligible (w : World) := clean p w ∧ Bound w p (2^29) ∧
  profile (route (value p w)).table.design.c = r

def failure (w : World) :=
  ∃ f, value (prepare (route (value p w))) w = some f ∧ w ∈ inconsistent (compiled f)

theorem registered : law {w | eligible p route r w ∧ failure p route w} ≤ 1 / 2^81 := by
  let q := OracleProgram.bind p fun x => prepare (route x)
  refine (measure_mono ?_).trans
    (WhirHonestStreamCases.registered q (Option.map compiled) r)
  rintro w ⟨⟨ok,small,eq⟩,f,hit,bad⟩
  obtain ⟨same,le⟩ := fits (route (value p w)) w f hit bad
  refine ⟨?_,compiled f,?_,same.trans eq,?_,bad⟩
  · intro o mem
    unfold q path at mem
    rw [OracleProgram.run_bind,ObservationReplay.run_bind,List.mem_append] at mem
    exact mem.elim (ok o) (guarded _ _ o)
  · unfold q
    rw [result,hit]
    rfl
  · unfold q path keys
    rw [OracleProgram.run_bind,ObservationReplay.run_bind,List.map_append,List.toFinset_append]
    exact (Nat.add_le_add_right ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right small _)) _).trans le

def program := OracleProgram.bind p fun x => audit (route x)

theorem output : law {w | eligible p route r w ∧ w ∈ event (program p route) incorrect} ≤
    1 / 2^81 := by
  refine (measure_mono ?_).trans (registered p route r)
  rintro w ⟨ok,a,hit,bad⟩
  refine ⟨ok,WhirHonestStreamDesign.output _ w ⟨a,?_,bad⟩⟩
  change value (program p route) w = some a at hit
  rw [program,result] at hit
  exact hit

theorem routed (safe : Guarded p) (size : ∀ w, Bound w p (2^29))
    (same : ∀ x, profile (route x).table.design.c = r) :
    law (event (program p route) incorrect) ≤ 1 / 2^81 := by
  refine (measure_mono ?_).trans (output p route r)
  intro w h
  exact ⟨⟨safe _ ,size w,same _⟩,h⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestStreamRouting
