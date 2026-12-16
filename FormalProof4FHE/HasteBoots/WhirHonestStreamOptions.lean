module
public import FormalProof4FHE.HasteBoots.WhirHonestStreamPublic
import all FormalProof4FHE.HasteBoots.WhirHonestStreamInfluence

@[expose] public section
/-! Count the audits that accepting transcripts can induce on one shared oracle. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStreamOptions
open InputIndexedOracle NativeTranscript MeasureTheory
open OracleProgram (Program)
open WhirHonestStreamInfluence (Audit select choices leads peak factor)
open WhirHonestStreamDesign (Request audit)
open WhirHonestStreamVerdict (loss)
open WhirHonestStreamRouting (program)
open WhirHonestSelectedVerifier (incorrect)
open WhirAcceptTransfer (event)
open WhirPreludeCases (logs)
open WhirSelectionBias (force force_measurable)
open scoped Classical
noncomputable section

variable {X : Type} (p : Program X) (route : X → Request)

def potential (q : Audit) : Set World := ⋃ t ∈ logs q, force t ⁻¹' leads p route q

def possible (w : World) := (choices p route).filter fun q => w ∈ potential p route q

theorem expectation : factor p route ≤ ∫⁻ w, ((possible p route w).card : ENNReal) ∂law := by
  have meas (q : Audit) : MeasurableSet (potential p route q) :=
    (logs q).finite_toSet.measurableSet_biUnion fun t _ =>
      (WhirHonestStreamInfluence.measurable p route q).preimage (force_measurable t)
  let f := fun q => (potential p route q).indicator (fun _ => (1 : ENNReal))
  have eq (w : World) : ((possible p route w).card : ENNReal) =
      ∑ q ∈ choices p route, f q w := by
    simp only [possible,f,Set.indicator,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  rw [funext eq,lintegral_finsetSum (f := f) _ (fun q _ => measurable_const.indicator (meas q))]
  refine Finset.sum_le_sum fun q _ => ?_
  unfold f
  rw [lintegral_indicator_const (meas q),one_mul]
  exact Finset.sup_le fun t ht => measure_mono (fun _ hw => Set.mem_iUnion₂.mpr ⟨t,ht,hw⟩)

theorem width (m : ℕ) (h : ∀ w, (possible p route w).card ≤ m) : factor p route ≤ m := by
  refine (expectation p route).trans ?_
  have b := lintegral_mono (μ := law) (f := fun w => ((possible p route w).card : ENNReal))
    (g := fun _ => (m : ENNReal)) (fun w => Nat.cast_le.mpr (h w))
  simpa using b

theorem menu (s : World → Finset Audit)
    (h : ∀ w q, q ∈ choices p route → ∀ t ∈ logs q,
      select p route (force t w) = q → q ∈ s w)
    (m : ℕ) (size : ∀ w, (s w).card ≤ m) : factor p route ≤ m := by
  apply width p route m
  intro w
  refine (Finset.card_le_card ?_).trans (size w)
  intro q hq
  obtain ⟨a,b⟩ := Finset.mem_filter.mp hq
  obtain ⟨t,ht,e⟩ := Set.mem_iUnion₂.mp b
  exact h w q a t ht e

theorem finite [Fintype X] : factor p route ≤ Fintype.card X := by
  apply menu p route (fun _ => Finset.univ.image (fun x => audit (route x)))
  · intro w q _ t _ e
    exact Finset.mem_image.mpr ⟨_,Finset.mem_univ _,e⟩
  · intro w
    exact Finset.card_image_le.trans_eq Finset.card_univ

theorem binary (probe : Program Bool) (pick : Bool → Request) :
    law (event (program probe pick) incorrect) ≤ 1 / 2^80 ∧
    law (loss (program probe pick)) ≤ 1 / 2^77 := by
  have b : factor probe pick ≤ 2 := by simpa using finite probe pick
  constructor
  · refine (WhirHonestStreamPublic.output probe pick).trans
      ((mul_le_mul_of_nonneg_right b zero_le).trans ?_)
    rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
    norm_num
  · refine (WhirHonestStreamPublic.statement probe pick).trans
      ((mul_le_mul_of_nonneg_right b zero_le).trans ?_)
    rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
    norm_num

end
end FormalProof4FHE.HasteBoots.WhirHonestStreamOptions
