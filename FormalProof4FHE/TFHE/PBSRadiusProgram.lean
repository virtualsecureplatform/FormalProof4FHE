module
public import FormalProof4FHE.TFHE.PBSRadiusJoint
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

def fits (n : ℕ) (os : List Op) (o : Op) :=
  (Cone.schedule n os o).length ≤ 847 ∧ Slide.check n (Cone.schedule n os o)

instance check (n : ℕ) (os : List Op) (o : Op) : Decidable (fits n os o) := by
  unfold fits
  infer_instance

def accepts (n : ℕ) : List Op → Prop
  | [] => True
  | o::os => accepts n os ∧ fits n os o

instance checks (n : ℕ) (os : List Op) : Decidable (accepts n os) := by
  induction os with
  | nil => exact isTrue trivial
  | cons o os ih =>
    rw [accepts]
    exact instDecidableAnd

def cost (n : ℕ) (os : List Op) (o : Op) :=
  if fits n os o then (Cone.schedule n os o).length else 0

def total (n : ℕ) : List Op → ℕ
  | [] => 0
  | o::os => total n os + cost n os o

theorem cost_le (n : ℕ) (os : List Op) : total n os ≤ os.length * 847 := by
  induction os with
  | nil => exact le_rfl
  | cons o os ih =>
    rw [total,List.length_cons,Nat.succ_mul]
    apply Nat.add_le_add ih
    rw [cost]
    split
    next h => exact h.1
    omega

def paid (d : ℕ) (os : List Op) (o : Op) (v : Batch (n+1)) :=
  (¬ exceptional v.1 ∧ fault d bits t os o v ∧ fits n os o) ∨ paidHere d bits t os o v

theorem paid_bound (hr : Rate d c) (os : List Op) (o : Op) :
    (stockLaw rows (n+1)).real (Set.ofPred (paid bits t d os o)) ≤
      ((cost n os o:ℝ) + c)/2^50 := by
  rw [cost]
  split
  next h =>
    refine (measureReal_mono ?_).trans (normal d bits t rows hr _ _ h.2 h.1)
    intro v hv
    rcases hv with ⟨hk,hf,_⟩|⟨hk,hf,_⟩ <;> exact ⟨hk,(cone_eq d bits t os o v).mpr hf⟩
  next h =>
    rw [Nat.cast_zero,zero_add]
    refine (measureReal_mono ?_).trans (hr bits rows t os o)
    exact fun v hv => hv.resolve_left (fun hh => h hh.2.2)

def openCase (d : ℕ) (v : Batch (n+1)) : List Op → Prop
  | [] => False
  | o::os => openCase d v os ∨ (¬ fits n os o ∧ ¬ missed bits t d v os ∧ fault d bits t os o v ∧
      ¬ test (secret v.1) t (Shared.Circuit.source bits) (Circuit.inputs bits v.1 v.2.1) os o v.2.2)

def remainder (d : ℕ) (os : List Op) (v : Batch (n+1)) :=
  ¬ base os v ∧ openCase bits t d v os

theorem closed (os : List Op) (h : accepts n os) (v : Batch (n+1)) : ¬ openCase bits t d v os := by
  induction os with
  | nil => exact id
  | cons o os ih =>
    rw [openCase]
    exact not_or.mpr ⟨ih h.1, fun he => he.1 h.2⟩

end Circuit.Radius
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
