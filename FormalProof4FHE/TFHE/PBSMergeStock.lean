module
public import FormalProof4FHE.TFHE.PBSMergeInput
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Shared.Circuit
open MeasureTheory ProbabilityTheory Words Words.Native Words.Fourier Words.Fourier.Stockham Projected
noncomputable section
set_option synthInstance.maxSize 4096

abbrev Batch (k m : ℕ) := Base × History k × History m × Draw
variable (t : Twiddles) (rows : RowLaws stock)
def distribution (k m : ℕ) : Measure (Batch k m) :=
  (uniform Base).prod ((history rows k).prod (pathLaw rows m))
instance distributionProb (k m : ℕ) : IsProbabilityMeasure (distribution rows k m) := by
  unfold distribution
  infer_instance

variable {n : ℕ} (bits : Fin (n+1) → Bool) (ops : List Op)
def failed (w : Batch (n+1) ops.length) :=
  ¬ validWires t (baseSetup w.1) (source bits)
    (fun _ => inputs (baseSetup w.1) bits w.2.1) ops w.2.2.1 w.2.2.2

/-- The bad event covers the encrypted inputs and all intermediate and
final wires. The secret exception is paid just once. -/
theorem stock_bound :
    (distribution rows (n+1) ops.length).real (Set.ofPred (failed t bits ops)) ≤
      1/2^44 + (n+1:ℕ) * (1/2^80) + ops.length * rate := by
  let μ := distribution rows (n+1) ops.length
  have hk : μ.real {v | ¬ FitsKey joint (baseSetup v.1)} ≤ 1/2^44 := by
    have hf : HasLaw Prod.fst (uniform Base) μ := measurePreserving_fst.hasLaw
    rw [hf.measureReal_eq (p := fun u => ¬ FitsKey joint (baseSetup u))
      ((Set.to_countable _).measurableSet)]
    have he (z : Setup stock) : FitsKey joint z ↔ FitsKey tight z :=
      ⟨fun h => ⟨h.low,h.high⟩, fun h => ⟨h.low,h.high⟩⟩
    simp only [he]
    exact Exact.key_tail
  have hi : μ.real {v | inputBad v.2.1} ≤ (n+1:ℕ) * (1/2^80) := by
    have hp : MeasurePreserving (fun v : Batch (n+1) ops.length => v.2.1) μ (history rows (n+1)) :=
      measurePreserving_fst.comp measurePreserving_snd
    rw [hp.hasLaw.measureReal_eq (p := inputBad) ((Set.to_countable _).measurableSet)]
    exact input_tail rows _
  have hn : (0:ℝ) ≤ ops.length * rate := by unfold rate; positivity
  have hb : μ.real {v | FitsKey joint (baseSetup v.1) ∧ ¬ inputBad v.2.1 ∧
      failed t bits ops v} ≤ ops.length * rate := by
    apply average _ _ hn
    intro u
    apply average _ _ hn
    intro m
    by_cases h : FitsKey joint (baseSetup u) ∧ ¬ inputBad m
    · simp only [h.1,h.2,not_false_eq_true,true_and]
      have h₀ : (experiment rows).real {v | ¬ ∀ i, good (source bits i) (baseSetup u)
          (inputs (baseSetup u) bits m i)} ≤ 0 := by
        simp [input_ok (baseSetup u) bits m h.2]
      exact (bound t (baseSetup u) rows (source bits) (fun _ => inputs (baseSetup u) bits m)
        h.1 le_rfl h₀ ops).trans (by rw [zero_add])
    · simpa only [← and_assoc,h,false_and,Set.ofPred_false,measureReal_empty] using hn
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    (add_le_add ((measureReal_union_le _ _).trans (add_le_add hk hi)) hb))
  intro w bad
  exact or_iff_not_imp_left.mpr fun h => ⟨not_not.mp (fun he => h (.inl he)),fun he => h (.inr he),bad⟩

/-- Two distinct previous bootstraps, then NAND of their outputs. -/
def fork : List Op := [nand 3 4,nand 0 1]
def joinNand : List Op := nand 0 1 :: fork
def joinXor : List Op := xorOps 0 1 ++ fork

theorem joinNand_truth (x : Fin 4 → Bool) :
    logic (source x) joinNand 0 = (!(!(x 2 && x 3) && !(x 0 && x 1))) := by
  rfl

theorem joinXor_truth (x : Fin 4 → Bool) :
    logic (source x) joinXor 0 = ((!(x 2 && x 3)) != (!(x 0 && x 1))) := by
  unfold joinXor
  rw [xor_truth]
  rfl

theorem joinNand40 (x : Fin 4 → Bool) :
    (distribution rows 4 joinNand.length).real (Set.ofPred (failed t x joinNand)) ≤ 1/2^40 :=
  (stock_bound t rows x joinNand).trans (by norm_num [joinNand,fork,rate])

theorem joinXor40 (x : Fin 4 → Bool) :
    (distribution rows 4 joinXor.length).real (Set.ofPred (failed t x joinXor)) ≤ 1/2^40 :=
  (stock_bound t rows x joinXor).trans (by norm_num [joinXor,xorOps,fork,rate])
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Shared.Circuit
