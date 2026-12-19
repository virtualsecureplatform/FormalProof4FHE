module
public import FormalProof4FHE.TFHE.PBSHistoryLeaf
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit
variable {n : ℕ} (t : Twiddles) (bits : Fin (n+1) → Bool)

/-- First failure on a new combined ciphertext with at least one feedback operand. -/
def pending (w : Batch (n+1)) : List Op → Prop
  | [] => False
  | o::os =>
    let s := secret w.1
    let f := inputs bits w.1 w.2.1
    let p := Shared.Circuit.source bits
    pending w os ∨ (¬ direct os o ∧ request s t f w.2.2 os o ∉ prior s t f w.2.2 os ∧
      ¬ fails s t p f os w.2.2 ∧ localFail s t p f os o w.2.2 ∧ ¬ test s t p f os o w.2.2)

def remaining (os : List Op) (w : Batch (n+1)) :=
  ¬ exceptional w.1 ∧ ¬ large w.2.1 ∧ pending t bits w os

theorem reduce (os : List Op) (w : Batch (n+1)) (h : residual t bits os w) :
    silent w.2.1.1 os ∨ remaining t bits os w := by
  obtain ⟨hk,hi,hu⟩ := h
  suffices silent w.2.1.1 os ∨ pending t bits w os from
    this.imp_right (fun hp => ⟨hk,hi,hp⟩)
  induction os with
  | nil => exact False.elim hu
  | cons o os ih =>
    rw [uncovered] at hu
    rw [silent,pending]
    rcases hu with h|⟨hp,hf,ht⟩
    · exact (ih h).imp Or.inl Or.inl
    by_cases hd : direct os o
    · exact Or.inl (Or.inr ⟨hd,leaf_test t bits w.1 w.2.1 os o hd w.2.2 ht⟩)
    exact Or.inr (Or.inr ⟨hd,novel _ _ _ _ _ os o hp hf,hp,hf,ht⟩)

variable (rows : RowLaws stock) (os : List Op)

theorem residual_bound :
    (stockLaw rows (n+1)).real (Set.ofPred (residual t bits os)) ≤
      os.length * (1/2^80) + (stockLaw rows (n+1)).real (Set.ofPred (remaining t bits os)) := by
  have hm : HasLaw (fun w : Batch (n+1) => w.2.1.1) (uniform (MasksIn (n+1)))
      (stockLaw rows (n+1)) :=
    (measurePreserving_fst.comp (measurePreserving_fst.comp measurePreserving_snd)).hasLaw
  have hs := silent_bound (n := n) os
  rw [← hm.measureReal_eq (p := fun m => silent m os) ((Set.to_countable _).measurableSet)] at hs
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans (add_le_add hs (le_refl _)))
  exact fun w hw => reduce t bits os w hw

theorem stock_bound (hg : 1 ≤ os.length) (hi : n+1 ≤ 2 * os.length) :
    (stockLaw rows (n+1)).real (Set.ofPred (failed t bits os)) ≤
      os.length * (2973/2^53) +
      (stockLaw rows (n+1)).real (Set.ofPred (remaining t bits os)) := by
  refine (circuit_bound rows t bits os).trans ((add_le_add_right
    (residual_bound t bits rows os) _).trans ?_)
  rw [← add_assoc]
  apply add_le_add_left
  have h₁ : (1:ℝ) ≤ os.length := by exact_mod_cast hg
  have h₂ : ((n+1:ℕ):ℝ) ≤ 2 * os.length := by exact_mod_cast hi
  have h₃ : (1:ℝ)/2^630 ≤ 1/2^80 := by gcongr <;> norm_num
  refine (add_le_add_left (add_le_add_left (add_le_add_left
    (add_le_add_right h₃ _) _) _) _).trans ?_
  linarith

def onlyInputs : List Op → Prop
  | [] => True
  | o::os => direct os o ∧ onlyInputs os

theorem no_pending (w : Batch (n+1)) (h : onlyInputs os) : ¬ pending t bits w os := by
  induction os with
  | nil => exact id
  | cons o os ih =>
    rw [pending]
    exact not_or.mpr ⟨ih h.2,fun hn => hn.1 h.1⟩

/-- Unconditional for any first layer, including aliases of the same input. -/
theorem layer40 (hg : 1 ≤ os.length) (hi : n+1 ≤ 2 * os.length) (hl : onlyInputs os) :
    (stockLaw rows (n+1)).real (Set.ofPred (failed t bits os)) ≤ os.length / 2^40 := by
  have he : Set.ofPred (remaining t bits os) = ∅ :=
    Set.eq_empty_of_forall_notMem fun w h => no_pending t bits os w hl h.2.2
  refine (stock_bound t bits rows os hg hi).trans ?_
  rw [he,measureReal_empty,add_zero]
  linarith [Nat.cast_nonneg (α := ℝ) os.length]

theorem decode_ok (s : Setup stock) (c : Cipher) (b : Bool) (h : inside s c b) :
    decodeWord (readPhase s c) = b := by
  have hc : (readPhase s c).val ≡ Native.phase s c [ZMOD 2^32] := by
    change ((BitVec.ofInt 32 _).toNat:ℤ) ≡ _ [ZMOD 2^32]
    rw [Native.unsigned,Int.ModEq,Int.emod_emod]
  exact Within.sign ((Native.close_congr hc).mpr h) (by decide : 8 < 42)

/-- The open probability obligation is confined to new feedback requests. -/
theorem sufficient40 (hg : 1 ≤ os.length) (hi : n+1 ≤ 2 * os.length)
    (hr : (stockLaw rows (n+1)).real (Set.ofPred (remaining t bits os)) ≤
      os.length * (5219/2^53)) :
    (stockLaw rows (n+1)).real (Set.ofPred (failed t bits os)) ≤ os.length / 2^40 := by
  exact (stock_bound t bits rows os hg hi).trans ((add_le_add_right hr _).trans (by linarith))

end Circuit
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
