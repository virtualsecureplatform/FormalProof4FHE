module
public import FormalProof4FHE.TFHE.PBSCoupledLocal
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Radius
open Double Triple.Dormant Coupled

set_option exponentiation.threshold 1024
variable {n : ℕ} {d c : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

theorem shrink {s : Setup stock} {x : Cipher} {i : Bool} {l k : ℕ}
    (hl : 0 < l) (hk : l ≤ k) (h : Aggregate.close s k x i) : Aggregate.close s l x i := by
  have hp : (0:ℝ) < l := by exact_mod_cast hl
  obtain ⟨e,he,hr⟩ := h
  exact ⟨e,he,hr.trans_le (one_div_le_one_div_of_le hp (by exact_mod_cast hk))⟩

def large256 (w : Word) := ¬ Within w.val 0 (1/256)

theorem fresh256 : (operand rows).real (Set.ofPred large256) ≤ 1/2^80 := by
  have hl : HasLaw (toWord 32) (operand rows) rows.br.measure :=
    ⟨(toWord_measurable _).aemeasurable,rfl⟩
  rw [← hl.measureReal_eq (p := large256) ((Set.to_countable _).measurableSet)]
  have ht : fits 79 (1/8-1/256) (stock.bkSD^2) = true := by decide +kernel
  have hv : (sqProxy (stock.bkSD:ℝ) : ℝ) = ((stock.bkSD^2:ℚ):ℝ) := by
    rw [Rat.cast_pow]; rfl
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add (oneSide ht hv rows.br.estimate) (oneSide ht hv rows.br.estimate.neg)).trans
      (by norm_num)))
  intro x hx
  refine le_abs.mp (show 1/8 - ((1/8-1/256:ℚ):ℝ) ≤ |quantize 32 x| from ?_)
  by_contra! h
  push_cast at h
  obtain ⟨k,hk⟩ := sampleWord_phase 32 x
  apply hx
  refine ⟨sampleWord 32 x + 2^32*k,?_,?_⟩
  · rw [word_value,zero_add]
    exact Int.modEq_iff_add_fac.mpr ⟨k,rfl⟩
  · push_cast
    rw [show ((sampleWord 32 x:ℝ)+4294967296*k)/2^32 = quantize 32 x by rw [hk]; ring]
    linarith

variable {n : ℕ}
def wideRead (os : List Op) (i : ℕ) (v : Batch (n+1)) :=
  os.length ≤ i ∧ large256 (v.2.1.2 (Fin.ofNat (n+1) (i-os.length)))

theorem read_bound (os : List Op) (i : ℕ) :
    (stockLaw rows (n+1)).real (Set.ofPred (wideRead os i)) ≤ 1/2^80 := by
  let j := Fin.ofNat (n+1) (i-os.length)
  let μ := stockLaw rows (n+1)
  have h : MeasurePreserving (fun w : Batch (n+1) => w.2.1) μ (inputLaw rows (n+1)) :=
    measurePreserving_fst.comp measurePreserving_snd
  have hl : HasLaw (fun w : Batch (n+1) => w.2.1.2 j) (operand rows) μ :=
    ((measurePreserving_eval (fun _ : Fin (n+1) => operand rows) j).comp
      (measurePreserving_snd.comp h)).hasLaw
  have hp := fresh256 rows
  rw [← hl.measureReal_eq (p := large256) ((Set.to_countable _).measurableSet)] at hp
  refine (measureReal_mono ?_).trans hp
  exact fun _ hv => hv.2


end Circuit.Radius
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
