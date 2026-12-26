module
public import FormalProof4FHE.TFHE.PBSRadiusInput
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
def missed (d : ℕ) (v : Batch (n+1)) : List Op → Prop
  | [] => False
  | o::os => missed d v os ∨ ¬ accurate d bits t v os o.1 ∨
      ¬ accurate d bits t v os o.2 ∨ ¬ accurate d bits t v (o::os) 0

theorem earlier (v : Batch (n+1)) (os : List Op) (h : ¬ missed bits t d v os)
    (i : ℕ) (hi : i < os.length) : accurate d bits t v os i := by
  induction os generalizing i with
  | nil => exact False.elim (Nat.not_lt_zero i hi)
  | cons o os ih =>
    rw [missed] at h
    rw [List.length_cons] at hi
    cases i with
    | zero => exact not_not.mp (not_or.mp (not_or.mp (not_or.mp h).2).2).2
    | succ i => exact ih (not_or.mp h).1 i (by omega)

theorem read_ok (h₀ : 42 ≤ d) (hd : d ≤ 256) (v : Batch (n+1)) (os : List Op) (h : ¬ missed bits t d v os)
    (i : ℕ) (hi : ¬ wideRead os i v) : accurate d bits t v os i := by
  by_cases hg : i < os.length
  · exact earlier bits t v os h i hg
  have hl := le_of_not_gt hg
  unfold accurate
  rw [eval_tree,raw_input _ _ _ hl,Layer.logic_leaf _ _ _ hl,run]
  let j := Fin.ofNat (n+1) (i-os.length)
  obtain ⟨e,h₁,h₂⟩ := not_not.mp (show ¬ large256 (v.2.1.2 j) from fun he => hi ⟨hl,he⟩)
  rw [zero_add] at h₁
  have he : Native.phase (secret v.1) (Circuit.inputs bits v.1 v.2.1 (i-os.length)) ≡
      encodeWord (Shared.Circuit.source bits (i-os.length)) + (v.2.1.2 j).val [ZMOD 2^32] :=
    encrypt_phase _ _ _ _
  exact shrink (by omega : 0 < d) hd ⟨e,he.trans (h₁.add_left _),by simpa using h₂⟩


def safeInputs (v : Batch (n+1)) : List Op → Prop
  | [] => True
  | o::os => safeInputs v os ∧ ¬ wideRead os o.1 v ∧ ¬ wideRead os o.2 v

theorem first (h₀ : 42 ≤ d) (hd : d ≤ 256) (v : Batch (n+1)) (os : List Op) (o : Op)
    (hp : ¬ missed bits t d v os) (hf : missed bits t d v (o::os)) (hi : safeInputs v (o::os)) :
    fault d bits t os o v := by
  have hl := read_ok bits t h₀ hd v os hp o.1 hi.2.1
  have hr := read_ok bits t h₀ hd v os hp o.2 hi.2.2
  rw [missed] at hf
  exact ⟨shrink (by decide) h₀ hl,shrink (by decide) h₀ hr,
    ((hf.resolve_left hp).resolve_left (not_not.mpr hl)).resolve_left (not_not.mpr hr)⟩

end Circuit.Radius
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
