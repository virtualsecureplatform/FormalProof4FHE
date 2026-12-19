module
public import FormalProof4FHE.TFHE.PBSMergeCircuit
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Shared.Circuit
open MeasureTheory ProbabilityTheory Words Words.Native Words.Fourier Words.Fourier.Stockham Projected
noncomputable section
set_option synthInstance.maxSize 4096
variable (rows : RowLaws stock)

def large (w : Word) := ¬ Within w.val 0 (1/42)

theorem fresh_tail : (operand rows).real (Set.ofPred large) ≤ 1/2^80 := by
  have hl : HasLaw (toWord 32) (operand rows) rows.br.measure :=
    ⟨(toWord_measurable _).aemeasurable,rfl⟩
  rw [← hl.measureReal_eq (p := large) ((Set.to_countable _).measurableSet)]
  have ht : fits 79 (1/8-1/42) (stock.bkSD^2) = true := by decide +kernel
  have hv : (sqProxy (stock.bkSD:ℝ) : ℝ) = ((stock.bkSD^2:ℚ):ℝ) := by
    rw [Rat.cast_pow]; rfl
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add (oneSide ht hv rows.br.estimate) (oneSide ht hv rows.br.estimate.neg)).trans
      (by norm_num)))
  intro x hx
  refine le_abs.mp (show 1/8 - ((1/8-1/42:ℚ):ℝ) ≤ |quantize 32 x| from ?_)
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
def inputBad (m : History n) := ∃ i, large (m i).2.2.1

theorem input_tail (n : ℕ) :
    (history rows n).real (Set.ofPred inputBad) ≤ n * (1/2^80) := by
  let A (i : Fin n) := {m : History n | large (m i).2.2.1}
  have hi (i) : (history rows n).real (A i) ≤ 1/2^80 := by
    have hp : MeasurePreserving (fun r : Fresh => r.2.2.1) (freshLaw rows) (operand rows) :=
      measurePreserving_fst.comp (measurePreserving_snd.comp measurePreserving_snd)
    have hl : HasLaw (fun m : History n => (m i).2.2.1) (operand rows) (history rows n) :=
      (hp.comp (measurePreserving_eval (fun _ : Fin n => freshLaw rows) i)).hasLaw
    unfold A
    rw [hl.measureReal_eq (p := large) ((Set.to_countable _).measurableSet)]
    exact fresh_tail rows
  refine (measureReal_mono ?_).trans ((measureReal_iUnion_fintype_le A).trans
    ((Finset.sum_le_sum (fun i _ => hi i)).trans (by simp)))
  intro m hm
  exact Set.mem_iUnion.mpr hm

def source (bits : Fin (n+1) → Bool) (i : ℕ) := bits (Fin.ofNat (n+1) i)
def inputs (s : Setup stock) (bits : Fin (n+1) → Bool) (m : History (n+1)) (i : ℕ) :=
  let r := m (Fin.ofNat (n+1) i)
  encrypt s (rightMask (r.2.1,r.1)) (source bits i) r.2.2.1

theorem input_ok (s : Setup stock) (bits : Fin (n+1) → Bool) (m : History (n+1))
    (hm : ¬ inputBad m) (i : ℕ) : good (source bits i) s (inputs s bits m i) := by
  let j := Fin.ofNat (n+1) i
  let ct := inputs s bits m i
  obtain ⟨e,h₁,h₂⟩ := not_not.mp (show ¬ large (m j).2.2.1 from fun h => hm ⟨j,h⟩)
  rw [zero_add] at h₁
  have he : Native.phase s ct ≡ encodeWord (source bits i) + (m j).2.2.1.val [ZMOD 2^32] :=
    encrypt_phase _ _ _ _
  have hr : ((readPhase s ct).val:ℤ) ≡ Native.phase s ct [ZMOD 2^32] := by
    change ((BitVec.ofInt 32 _).toNat:ℤ) ≡ _ [ZMOD _]
    rw [Native.unsigned]
    exact Int.emod_emod _ _
  unfold good
  rw [outsideAt_iff _ _ (by decide : 8 < Wide.lim.d)]
  exact not_not.mpr ⟨e,hr.trans (he.trans (h₁.add_left _)),by simpa [Wide.lim] using h₂⟩
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Shared.Circuit
