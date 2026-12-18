module
public import FormalProof4FHE.HasteBoots.WhirMultiObserve
public import FormalProof4FHE.HasteBoots.WhirMultiFeedback

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirMultiRead
open InputIndexedOracle NativeTranscript MeasureTheory
open OracleProgram (Program run)
open WhirHonestAdaptivePlan (value cost)
open WhirSharedMachine (shared)
open WhirMultiObserve (Seen branch pair map)
open OracleHistoryCharge
open scoped Classical
noncomputable section

theorem common : Measurable shared := by
  apply Measurable.of_eval
  rintro (c|⟨x,j⟩)
  · exact measurable_pi_apply (.inl c : Coordinate)
  · exact measurable_pi_apply (.inl (x,0+j.val) : Coordinate)

theorem outcome {A : Type} (p : Program A) : Seen (fun w => (value p w,cost p w)) := by
  let P := run p
  have rp := OracleProgram.run_replay p
  let : Countable (Histories P) := histories_countable rp
  let history : World → Histories P := fun w => ⟨(P (shared w)).run,shared w,rfl⟩
  have h : Seen history := by
    intro a
    simp only [Subtype.ext_iff,history]
    exact common (fiber_measurable rp a)
  exact map h (fun i => (i.val.1,i.val.2.length))

abbrev Tape := World × World

theorem online {A : Type} (p : Program A) :
    Seen (fun w : Tape => (value p w.2,cost p w.2)) :=
  fun a => measurable_snd (outcome p a)

theorem setup {A : Type} (p : Program A) :
    Seen (fun w : Tape => (value p w.1,cost p w.1)) :=
  fun a => measurable_fst (outcome p a)

end
end FormalProof4FHE.HasteBoots.WhirMultiRead
