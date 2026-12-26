module
public import FormalProof4FHE.TFHE.PBSLayerStock
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Layer
open Double Triple.Dormant

variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

def accurate (v : Batch (n+1)) (os : List Op) (i : ℕ) :=
  Aggregate.good (secret v.1) t (Shared.Circuit.source bits)
    (Circuit.inputs bits v.1 v.2.1) os v.2.2 i

/-- Simultaneous radius check for all gate outputs and both operands
at every read. Untouched primary inputs are outside this event. -/
def missed (v : Batch (n+1)) : List Op → Prop
  | [] => False
  | o::os => missed v os ∨ ¬ accurate bits t v os o.1 ∨
      ¬ accurate bits t v os o.2 ∨ ¬ accurate bits t v (o::os) 0

theorem earlier (v : Batch (n+1)) (os : List Op) (h : ¬ missed bits t v os)
    (i : ℕ) (hi : i < os.length) : accurate bits t v os i := by
  induction os generalizing i with
  | nil => exact False.elim (Nat.not_lt_zero i hi)
  | cons o os ih =>
    rw [missed] at h
    rw [List.length_cons] at hi
    cases i with
    | zero => exact not_not.mp (not_or.mp (not_or.mp (not_or.mp h).2).2).2
    | succ i => exact ih (not_or.mp h).1 i (by omega)

def wideRead (os : List Op) (i : ℕ) (v : Batch (n+1)) :=
  os.length ≤ i ∧ Aggregate.large48 (v.2.1.2 (Fin.ofNat (n+1) (i-os.length)))

theorem read_bound (os : List Op) (i : ℕ) :
    (stockLaw rows (n+1)).real (Set.ofPred (wideRead os i)) ≤ 1/2^80 := by
  let j := Fin.ofNat (n+1) (i-os.length)
  let μ := stockLaw rows (n+1)
  have h : MeasurePreserving (fun w : Batch (n+1) => w.2.1) μ (inputLaw rows (n+1)) :=
    measurePreserving_fst.comp measurePreserving_snd
  have hl : HasLaw (fun w : Batch (n+1) => w.2.1.2 j) (operand rows) μ :=
    ((measurePreserving_eval (fun _ : Fin (n+1) => operand rows) j).comp
      (measurePreserving_snd.comp h)).hasLaw
  have hp := Aggregate.fresh48 rows
  rw [← hl.measureReal_eq (p := Aggregate.large48) ((Set.to_countable _).measurableSet)] at hp
  refine (measureReal_mono ?_).trans hp
  exact fun _ hv => hv.2

theorem logic_leaf (f : ℕ → Bool) (os : List Op) (i : ℕ) (h : os.length ≤ i) :
    logic f os i = f (i-os.length) := by
  induction os generalizing i with
  | nil => rfl
  | cons o os ih =>
    rw [List.length_cons] at h
    cases i with
    | zero => omega
    | succ i =>
      rw [List.length_cons,Nat.succ_sub_succ_eq_sub]
      exact ih i (by omega)

theorem read_ok (v : Batch (n+1)) (os : List Op) (h : ¬ missed bits t v os)
    (i : ℕ) (hi : ¬ wideRead os i v) : accurate bits t v os i := by
  by_cases hg : i < os.length
  · exact earlier bits t v os h i hg
  have hl := le_of_not_gt hg
  unfold accurate Aggregate.good
  rw [eval_tree,raw_input _ _ _ hl,logic_leaf _ _ _ hl,run]
  let j := Fin.ofNat (n+1) (i-os.length)
  obtain ⟨e,h₁,h₂⟩ := not_not.mp (show ¬ Aggregate.large48 (v.2.1.2 j) from fun he => hi ⟨hl,he⟩)
  rw [zero_add] at h₁
  have he : Native.phase (secret v.1) (Circuit.inputs bits v.1 v.2.1 (i-os.length)) ≡
      encodeWord (Shared.Circuit.source bits (i-os.length)) + (v.2.1.2 j).val [ZMOD 2^32] :=
    encrypt_phase _ _ _ _
  exact ⟨e,he.trans (h₁.add_left _),by simpa using h₂⟩

end Circuit.Layer
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
