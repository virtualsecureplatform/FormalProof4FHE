module
public import FormalProof4FHE.TFHE.PBSHistoryCircuit
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit
variable (rows : RowLaws stock)
def secret (k : Secret) := baseSetup (k.1,k.2,0,0)
def exceptional (k : Secret) := ¬ FitsKey joint (secret k) ∨ ¬ ActiveKey (secret k)

include rows in
theorem secret_bound : (uniform Secret).real (Set.ofPred exceptional) ≤ 1/2^44 + 1/2^630 := by
  have hu : MeasurePreserving (fun u : Random => u.1.1) (uniform Random) (uniform Secret) := by
    rw [uniform_prod (α := Fixed),uniform_prod (α := Secret)]
    exact measurePreserving_fst.comp measurePreserving_fst
  have : IsProbabilityMeasure (pairNoise rows) := by unfold pairNoise; infer_instance
  let μ := Triple.law rows
  have hp : HasLaw (fun u : Triple.Sample => u.1.1.1) (uniform Secret) μ :=
    (hu.comp measurePreserving_fst).hasLaw
  rw [← hp.measureReal_eq (p := exceptional) ((Set.to_countable _).measurableSet)]
  exact (measureReal_union_le _ _).trans (add_le_add (weight_bound rows)
    (zero_bound rows))

abbrev MasksIn (n : ℕ) := Fin n → RightMask
abbrev Inputs (n : ℕ) := MasksIn n × (Fin n → Word)
def inputLaw (n : ℕ) := (uniform (MasksIn n)).prod (Measure.pi (fun _ : Fin n => operand rows))
instance inputProb (n : ℕ) : IsProbabilityMeasure (inputLaw rows n) := by unfold inputLaw; infer_instance

variable {n : ℕ}
def large (m : Inputs n) := ∃ i, Shared.Circuit.large (m.2 i)

theorem input_bound (n : ℕ) :
    (inputLaw rows n).real (Set.ofPred large) ≤ n * (1/2^80) := by
  let A (i : Fin n) := {m : Inputs n | Shared.Circuit.large (m.2 i)}
  have hi (i) : (inputLaw rows n).real (A i) ≤ 1/2^80 := by
    have hl : HasLaw (fun m : Inputs n => (m.2 i)) (operand rows) (inputLaw rows n) :=
      ((measurePreserving_eval (fun _ : Fin n => operand rows) i).comp measurePreserving_snd).hasLaw
    unfold A
    rw [hl.measureReal_eq (p := Shared.Circuit.large) ((Set.to_countable _).measurableSet)]
    exact Shared.Circuit.fresh_tail rows
  refine (measureReal_mono ?_).trans ((measureReal_iUnion_fintype_le A).trans
    ((Finset.sum_le_sum (fun i _ => hi i)).trans (by simp)))
  exact fun _ h => Set.mem_iUnion.mpr h

variable (t : Twiddles) (bits : Fin (n+1) → Bool) (os : List Op)
def inputs (k : Secret) (m : Inputs (n+1)) (i : ℕ) :=
  let v := Fin.ofNat (n+1) i
  encrypt (secret k) (rightMask (m.1 v)) (Shared.Circuit.source bits i) (m.2 v)

theorem input_ok (k : Secret) (m : Inputs (n+1)) (hm : ¬ large m) (i : ℕ) :
    inside (secret k) (inputs bits k m i) (Shared.Circuit.source bits i) := by
  let j := Fin.ofNat (n+1) i
  obtain ⟨e,h₁,h₂⟩ := not_not.mp (show ¬ Shared.Circuit.large (m.2 j) from fun h => hm ⟨j,h⟩)
  rw [zero_add] at h₁
  have he : Native.phase (secret k) (inputs bits k m i) ≡
      encodeWord (Shared.Circuit.source bits i) + (m.2 j).val [ZMOD 2^32] :=
    encrypt_phase _ _ _ _
  exact ⟨e,he.trans (h₁.add_left _),by simpa using h₂⟩

abbrev Batch (n : ℕ) := Secret × Inputs n × Sample
def stockLaw (n : ℕ) := (uniform Secret).prod ((inputLaw rows n).prod (law rows))
instance stockProb (n : ℕ) : IsProbabilityMeasure (stockLaw rows n) := by unfold stockLaw; infer_instance

def failed (w : Batch (n+1)) :=
  fails (secret w.1) t (Shared.Circuit.source bits) (inputs bits w.1 w.2.1) os w.2.2

def residual (w : Batch (n+1)) :=
  ¬ exceptional w.1 ∧ ¬ large w.2.1 ∧
    uncovered (secret w.1) t (Shared.Circuit.source bits) (inputs bits w.1 w.2.1) os w.2.2

def accounted (w : Batch (n+1)) :=
  ¬ exceptional w.1 ∧
    charged (secret w.1) t (Shared.Circuit.source bits) (inputs bits w.1 w.2.1) os w.2.2

theorem accounted_bound :
    (stockLaw rows (n+1)).real (Set.ofPred (accounted t bits os)) ≤ os.length * (6303/2^53) := by
  have hn : (0:ℝ) ≤ os.length * (6303/2^53) := by positivity
  apply Gates.average _ _ hn
  intro k
  by_cases h : exceptional k
  · simpa only [accounted,h,not_true,false_and,Set.ofPred_false,measureReal_empty] using hn
  simp only [accounted,h,not_false_eq_true,true_and]
  apply Gates.average _ _ hn
  intro m
  exact charged_bound (secret k) t (Shared.Circuit.source bits) (inputs bits k m) rows (not_not.mp (not_or.mp h).1) (not_not.mp (not_or.mp h).2) os

theorem circuit_bound :
    (stockLaw rows (n+1)).real (Set.ofPred (failed t bits os)) ≤
      (1/2^44 + 1/2^630 + (n+1:ℕ) * (1/2^80) + os.length * (6303/2^53)) +
      (stockLaw rows (n+1)).real (Set.ofPred (residual t bits os)) := by
  let μ := stockLaw rows (n+1)
  have hk : μ.real {w | exceptional w.1} ≤ 1/2^44 + 1/2^630 := by
    have h : HasLaw Prod.fst (uniform Secret) μ := measurePreserving_fst.hasLaw
    rw [h.measureReal_eq (p := exceptional) ((Set.to_countable _).measurableSet)]
    exact secret_bound rows
  have hi : μ.real {w | large w.2.1} ≤ (n+1:ℕ) * (1/2^80) := by
    have h : HasLaw (fun w : Batch (n+1) => w.2.1) (inputLaw rows (n+1)) μ :=
      (measurePreserving_fst.comp measurePreserving_snd).hasLaw
    rw [h.measureReal_eq (p := large) ((Set.to_countable _).measurableSet)]
    exact input_bound rows _
  have hu := (measureReal_union_le _ _).trans (add_le_add hk hi)
  have hc := (measureReal_union_le _ _).trans (add_le_add hu (accounted_bound rows t bits os))
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans (add_le_add hc (le_refl _)))
  intro w hw
  by_cases he : exceptional w.1
  · exact Or.inl (Or.inl (Or.inl he))
  by_cases hl : large w.2.1
  · exact Or.inl (Or.inl (Or.inr hl))
  rcases cover _ t _ _ (input_ok bits w.1 w.2.1 hl) os w.2.2 hw with h|h
  · exact Or.inl (Or.inr ⟨he,h⟩)
  exact Or.inr ⟨he,hl,h⟩

end Circuit
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
