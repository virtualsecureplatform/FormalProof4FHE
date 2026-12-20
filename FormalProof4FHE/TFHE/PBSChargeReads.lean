module
public import FormalProof4FHE.TFHE.PBSRootedStep
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Charge
open Double Triple.Dormant Coupled
variable {n d : ℕ} (bits : Fin (n+1) → Bool) (t : Twiddles)
  (rows : RowLaws stock) (os : List Op) (o : Op)
local notation "P" => stockLaw rows (n+1)
local notation "F" => fun ps => Set.ofPred (Tilt.failure bits t d ps)

/-- Only a primary operand of the current gate can require the
primary-error tail. Already computed operands use the prefix event. -/
theorem read (hd : 55 ≤ d) (v : Batch (n+1)) (h : ¬ Tilt.failure bits t d os v) (i : ℕ)
    (hi : ¬ Radius.wideRead os i v) : accurate 42 bits t v os i := by
  by_cases hg : i < os.length
  · exact Radius.shrink (by decide) (show 42 ≤ d by omega)
      ((Tilt.word_iff hd _ _ _).mp (not_not.mp fun he => h ⟨i,hg,he⟩))
  have hl := le_of_not_gt hg
  unfold accurate
  rw [eval_tree,raw_input _ _ _ hl,Layer.logic_leaf _ _ _ hl,run]
  let j := Fin.ofNat (n+1) (i-os.length)
  obtain ⟨e,h₁,h₂⟩ := not_not.mp (show ¬ Radius.large256 (v.2.1.2 j) from fun he => hi ⟨hl,he⟩)
  rw [zero_add] at h₁
  have he : Native.phase (secret v.1) (Circuit.inputs bits v.1 v.2.1 (i-os.length)) ≡
      encodeWord (Shared.Circuit.source bits (i-os.length)) + (v.2.1.2 j).val [ZMOD 2^32] :=
    encrypt_phase _ _ _ _
  exact Radius.shrink (by decide) (by decide : 42 ≤ 256)
    ⟨e,he.trans (h₁.add_left _),by simpa using h₂⟩

theorem localize (hd : 55 ≤ d) (v : Batch (n+1)) (h : Tilt.failure bits t d (o::os) v) :
    Tilt.failure bits t d os v ∨ (Radius.wideRead os o.1 v ∨ Radius.wideRead os o.2 v) ∨
      fault d bits t os o v := by
  refine or_iff_not_imp_left.mpr fun ho => or_iff_not_imp_left.mpr fun hw => ?_
  obtain ⟨hl,hr⟩ := not_or.mp hw
  refine ⟨read bits t os hd v ho _ hl,read bits t os hd v ho _ hr,?_⟩
  obtain ⟨i,hi,hf⟩ := h
  cases i with
  | zero => exact fun ha => hf ((Tilt.word_iff hd _ _ _).mpr ha)
  | succ i => exact False.elim (ho ⟨i,Nat.lt_of_succ_lt_succ hi,hf⟩)
end Circuit.Charge
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
