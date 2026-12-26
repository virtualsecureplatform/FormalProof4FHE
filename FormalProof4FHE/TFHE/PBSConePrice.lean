module
public import FormalProof4FHE.TFHE.PBSConeGate
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Cone
open Double Triple.Dormant

set_option exponentiation.threshold 1024
local instance (os : List Op) (o : Op) : Decidable (Layer.shallow os o) := by
  unfold Layer.shallow
  infer_instance


/-- Cost in units of 2⁻⁵⁰. An unaccepted gate still pays the
ordinary translation estimate. Its other cases are in remainder. -/
def cost (n : ℕ) (os : List Op) (o : Op) : ℕ :=
  if Layer.shallow os o then 41 else
  if fits n 847 os o then 32 + (schedule n os o).length else 32

def total (n : ℕ) : List Op → ℕ
  | [] => 0
  | o::os => total n os + cost n os o

theorem fits_mono {n d : ℕ} {os : List Op} {o : Op} (h : fits n d os o) (hd : d ≤ 847) :
    fits n 847 os o :=
  h.imp_right fun hs => ⟨hs.1.trans hd,hs.2⟩

theorem total_le (n d : ℕ) (os : List Op) (h : accepts n d os) :
    total n os ≤ os.length * (32+max d 9) := by
  induction os with
  | nil => simp [total]
  | cons o os ih =>
    rw [total,List.length_cons,Nat.succ_mul]
    refine Nat.add_le_add (ih h.1) ?_
    rw [cost]
    split
    · omega
    next hn =>
      have hh := (h.2.resolve_left hn).1
      split <;> omega

variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

def paid (os : List Op) (o : Op) (v : Batch (n+1)) :=
  Layer.failedHere bits t os o v ∧
    (fits n 847 os o ∨ test (secret v.1) t (Shared.Circuit.source bits)
      (Circuit.inputs bits v.1 v.2.1) os o v.2.2)

theorem paid_bound (os : List Op) (o : Op) :
    (stockLaw rows (n+1)).real (Set.ofPred (paid bits t os o)) ≤ (cost n os o : ℝ)/2^50 := by
  rw [cost]
  split
  next h =>
    refine (measureReal_mono ?_).trans ((Layer.here bits rows t os o h).trans ?_)
    · exact fun _ hv => hv.1
    norm_num
  next ha =>
    split
    next h =>
      refine (measureReal_mono (s₂ := Set.ofPred (Layer.failedHere bits t os o)) ?_).trans ?_
      · exact fun _ hv => hv.1
      rw [same_event bits t]
      obtain ⟨hn,hs⟩ := h.resolve_left ha
      refine (Slide.present bits rows t _ _ hs hn).trans ?_
      rw [schedule,Nat.cast_add,Nat.cast_ofNat,add_comm]
    next hn =>
      refine (measureReal_mono ?_).trans ((Fiber.paid_bound bits rows t os o).trans ?_)
      · exact fun _ hv => ⟨hv.1,hv.2.resolve_left hn⟩
      norm_num

end Circuit.Cone
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
