module
public import FormalProof4FHE.HasteBoots.WhirRoundDistribution

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirRoundProduct
open InputIndexedOracle NativeTranscript MeasureTheory
open WhirRoundSequence
open WhirGroundQueries (answer)
open WhirRoundCompletion (retainedEvent)
open WhirRoundDistribution (next_list vector)
open WhirPartialQueries (fraction freeCount)
open WhirLifetimeSearch (path on_path)
open WhirPreludeCases (tape)
open WhirPriorQueries (Result accepted hit untouched)
open scoped Classical
noncomputable section

variable (c : Round) (plan : Schedule)

def rate := ⨆ (s : State) (a : Result), fraction c.bits (c.good s a)

theorem rate_le : rate c ≤ 1 := by
  refine iSup_le fun s => iSup_le fun a => ?_
  unfold fraction
  apply ENNReal.div_le_of_le_mul
  rw [one_mul]
  have h := Finset.card_le_univ (c.good s a)
  rw [Fintype.card_fin] at h
  exact_mod_cast h

def cost : Schedule → ENNReal
  | .begin _ _ => 1
  | .add past r => cost past * rate r ^ r.count

def prior := prefixRun c (total plan)
def keep (z : State × Result) := z.1.agree

theorem fresh_word {select : State × Result → Prop} (l : WhirLogSelection.Trace)
    (hl : l ∈ accepted (prior c plan) select) (i : Fin c.count) :
    WhirPartialQueries.fresh c.bits l (key c (WhirLogSelection.chosen (prior c plan) l)) i := by
  have eq : path (prior c plan) (tape l) = l :=
    (on_path _ _ (Finset.mem_filter.mp hl).1 _).mp (fun _ _ => rfl)
  have no : key c (WhirLogSelection.chosen (prior c plan) l) ∉
      WhirMerkleCache.keys (path (prior c plan) (tape l)) := fresh c plan (tape l)
  rw [eq] at no
  exact fun _ _ m => no (WhirAdaptiveInputs.touched _ _ _ m)

theorem free (l : WhirLogSelection.Trace) (hl : l ∈ accepted (prior c plan) keep) :
    c.count ≤ freeCount c.bits l (key c (WhirLogSelection.chosen (prior c plan) l)) c.count := by
  have all := fresh_word c plan l hl
  simp [freeCount,all]

theorem step :
    law {w | (answer (total (.add plan c)) w).agree} ≤
      law {w | (answer (total plan) w).agree} * rate c ^ c.count := by
  have bound := untouched (prior c plan) keep (key c) c.bits c.count
    (fun _ z => c.good z.1 z.2) c.fits (rate c) (rate_le c) c.count
    (fun _ _ => le_iSup_of_le _ (le_iSup_of_le _ le_rfl)) (free c plan)
  refine (measure_mono ?_).trans (bound.trans ?_)
  · intro w h
    rw [Set.mem_ofPred_eq,total,extended] at h
    simp only [advance,WhirJointQueries.unique_iff,next_list] at h
    refine ⟨h.1,?_⟩
    intro i
    have hi := h.2 (vector c plan w i).val (List.mem_map.mpr
      ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,rfl⟩)
    obtain ⟨k,hk,e⟩ := Finset.mem_image.mp hi
    have same : k = vector c plan w i := Fin.ext e
    rw [same] at hk
    exact hk
  · simp only [prior,keep,prefix_value,le_refl]

theorem product :
    law {w | (answer (total plan) w).agree} ≤ cost plan := by
  induction plan with
  | begin => exact prob_le_one
  | add past r ih => exact (step r past).trans (mul_le_mul_of_nonneg_right ih zero_le)

theorem stopped_product : law (retainedEvent plan State.agree) ≤ cost plan :=
  (measure_mono (WhirRoundCompletion.subset plan State.agree)).trans (product plan)

end
end FormalProof4FHE.HasteBoots.WhirRoundProduct
