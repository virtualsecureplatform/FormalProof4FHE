module
public import FormalProof4FHE.HasteBoots.WhirHonestStreamAlternatives
import all FormalProof4FHE.HasteBoots.WhirHonestStreamSeparated

@[expose] public section
/-! Full statement and output soundness from the number of realized header alternatives. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStreamHeaderRisk
open InputIndexedOracle NativeTranscript MeasureTheory
open OracleProgram (Program)
open WhirHonestAdaptivePlan (value result)
open WhirHonestStreamDesign (Request audit)
open WhirHonestStreamRouting (program)
open WhirHonestStreamAlternatives (request keys count width cover)
open WhirHonestStreamVerdict (loss risk)
open WhirHonestSelectedVerifier (incorrect)
open WhirAcceptTransfer (event)
open WhirFixedAssignment (Fixed compiled)
open scoped Classical
noncomputable section

variable {X : Type} (p : Program X) (route : X → Request)

def failure (bad : Fixed → World → Prop) (q : Program (Option Fixed)) :=
  {w | ∃ f, value q w = some f ∧ bad f w}

theorem transfer (bad : Fixed → World → Prop) (ε : ENNReal)
    (bound : ∀ r, law (failure bad (audit r)) ≤ ε) :
    law (failure bad (program p route)) ≤ count p route * ε := by
  let e := fun k => ⋃ i : Fin (width p route k), failure bad (audit (request p route k i.val))
  refine (measure_mono ?_).trans ((measure_biUnion_finset_le (keys p route) e).trans ?_)
  · rintro w ⟨f,hit,no⟩
    obtain ⟨k,hk,i,ok⟩ := cover p route w f hit
    exact Set.mem_iUnion₂.mpr ⟨k,hk,Set.mem_iUnion.mpr ⟨i,f,ok,no⟩⟩
  unfold count
  rw [Nat.cast_sum,Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  refine (measure_iUnion_le _).trans ?_
  rw [tsum_fintype]
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun i : Fin (width p route k) => fun _ =>
      bound (request p route k i.val))

theorem statement : law (loss (program p route)) ≤ count p route * (1 / 2^78) :=
  transfer p route (fun f w => w ∈ WhirStatement.violation (compiled f)) _ risk

theorem output : law (event (program p route) incorrect) ≤ count p route * (1 / 2^81) :=
  transfer p route (fun f _ => incorrect f) _ WhirHonestStreamSeparated.wrong

theorem certificate :
    ∃ e : Set World, law e ≤ count p route * (1 / 2^78) ∧ ∀ w ∉ e, ∀ f,
      value (program p route) w = some f → WhirHonestStreamSemantic.certified (compiled f) w := by
  refine ⟨_,statement p route,?_⟩
  intro w safe f hit
  rw [program,result] at hit
  refine WhirHonestStreamVerdict.certified _ f w hit ?_
  rintro ⟨g,h,bad⟩
  exact safe ⟨g,by rw [program,result]; exact h,bad⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestStreamHeaderRisk
