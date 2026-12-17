module
public import FormalProof4FHE.HasteBoots.WhirHonestStreamChoiceReply

@[expose] public section
/-! Extract a single profitable response from any violation of the eighty-bit target. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStreamChoiceBudget
open InputIndexedOracle NativeTranscript MeasureTheory
open OracleProgram (Program run)
open WhirHonestAdaptivePlan (value cost result)
open WhirGroundQueries (answer)
open WhirLifetimeSearch (path member on_path)
open WhirLogSelection (Trace seen record chosen fixed)
open WhirAuxFinish (cell)
open WhirPreludeCases (logs tape)
open WhirHonestStreamDomain (name)
open WhirSharedMachine (shared)
open scoped Classical
noncomputable section

open WhirHonestStreamSplitRequest (check falseClaim forged allPaths)
open WhirHonestStreamSplitPool (failures possible weight)
open WhirHonestStreamDesign (Request audit)
open WhirHonestStreamSplitBias (selects probability)
open WhirSelectionBias (force force_measurable)

open WhirHonestStreamContactBase (fixedRisk)

open WhirHonestStreamChoiceStep (Reply History fiber payoff Step Local partition total)

open WhirHonestStreamChoiceMass (positions support response combine score risk exactRisk unchanged)
open WhirHonestStreamContactBase (losing)

open WhirHonestStreamChoiceReply (chance price increase)

def Covers (q : ℕ) (rate : ENNReal) :=
  ∀ j < q, ∀ a u, History j (assignment a u) → ∀ x off n,
    ∃ fee : Reply n → ENNReal,
      (∑ y, chance a u x off n y * fee y ≤ rate * law (assignment a u)) ∧
      ∀ y v, v ∈ assignment a u → v ∈ fiber x off n y → ∀ r,
        risk (a ∪ positions x off n) v r ≤ risk a u r + fee y

theorem sufficient (q : ℕ) (rate : ENNReal) (h : Covers q rate) : Local q rate := by
  intro j lt e hist x off n
  rcases Set.eq_empty_or_nonempty e with rfl|⟨u,m⟩
  · exact WhirHonestStreamChoiceStep.known _ _ _ _ (fun _ => 0) (Set.empty_subset _) _
  obtain ⟨a,rfl⟩ := support hist u m
  obtain ⟨fee,small,ok⟩ := h j lt a u hist x off n
  exact WhirHonestStreamChoiceReply.average a u x off n rate fee small ok

theorem arithmetic : (1 : ENNReal) / 2^81 + ((2^42 : ℕ) : ENNReal) * (1 / 2^123) ≤ 1 / 2^80 := by
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add,ENNReal.toReal_div,ENNReal.toReal_pow,
    ENNReal.toReal_one,ENNReal.toReal_ofNat,ENNReal.toReal_natCast,ENNReal.toReal_mul]
  norm_num

variable {X : Type} (p : Program X) (route : X → Request)

theorem eighty (h : Local (2^42) (1 / 2^123)) :
    law {w | cost p w ≤ 2^42 ∧ w ∈ forged p route} ≤ 1 / 2^80 :=
  (WhirHonestStreamChoiceTree.bound p route _ _ h).trans arithmetic

theorem witness (h : 1 / 2^80 < law {w | cost p w ≤ 2^42 ∧ w ∈ forged p route}) :
    ∃ j < 2^42, ∃ a u, History j (assignment a u) ∧
      ∃ x off n, ∃ f : Reply n → Request,
        (∀ y, law (assignment a u ∩ falseClaim (f y)) + (1 / 2^123) * law (assignment a u) <
          payoff (assignment a u) x off n f) ∧
        ∃ y v, v ∈ assignment a u ∧ v ∈ fiber x off n y ∧
          ∃ r, risk a u r + 1 / 2^123 < risk (a ∪ positions x off n) v r := by
  have no : ¬ Local (2^42) (1 / 2^123) := fun ok => h.not_ge (eighty p route ok)
  unfold Local at no
  push Not at no
  obtain ⟨j,lt,e,hist,x,off,n,fail⟩ := no
  rcases Set.eq_empty_or_nonempty e with rfl|⟨u,m⟩
  · exact (fail (WhirHonestStreamChoiceStep.known _ _ _ _ (fun _ => 0) (Set.empty_subset _) _)).elim
  obtain ⟨a,rfl⟩ := support hist u m
  have gain : ∃ y v, v ∈ assignment a u ∧ v ∈ fiber x off n y ∧
      ∃ r, risk a u r + 1 / 2^123 < risk (a ∪ positions x off n) v r := by
    by_contra! ok
    apply fail
    apply WhirHonestStreamChoiceReply.average _ _ _ _ _ _ (fun _ => 1 / 2^123) _ ok
    rw [← Finset.sum_mul,mul_comm]
    exact (congrArg (fun z : ENNReal => 1 / 2^123 * z) (total (assignment a u) x off n)).le
  unfold Step at fail
  push Not at fail
  obtain ⟨f,hf⟩ := fail
  exact ⟨j,lt,a,u,hist,x,off,n,f,hf,gain⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestStreamChoiceBudget
