module
public import FormalProof4FHE.TFHE.PBSNibbleCharge
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Pinned
open Triple.Dormant Nibble
open Merge (Frame)
open Response (Fixed attach)
open Hybrid (Registers)
variable (t : Twiddles) (k : Response.Fixed)
variable (f : Registers) (os : List Op) (o : Op) (W : SwitchMasks)
variable {ι : Type} (P : ι → ℕ) (C : Cells)
open scoped Classical

def supported := ∀ J, covers J P → respects C J

/-- The selected indices cover the earlier requests that may move.
Only entries strictly before the current request are consulted. -/
def ready (L : HistoryLog) (n : ℕ) (c : Cipher) : Prop :=
  ∃ J D, covers J P ∧ disjoint J ∧ (∀ i j, J i = some j → j < n) ∧
    entries J D L n ∧ ∀ i, scaled i (coeff c (D i))

def enabled (n : ℕ) (o : Op) (b : Book) :=
  ready P b.log n (Hybrid.query b.regs o)

theorem enabled_iff (n : ℕ) (b : Book) :
    enabled P n o b ↔ ∃ J, covers J P ∧ exposed J b n o := by
  constructor
  · rintro ⟨J,D,hc,h⟩
    exact ⟨J,hc,D,h⟩
  rintro ⟨J,hc,D,h⟩
  exact ⟨J,D,hc,h⟩

/-- Patch only the indices, paying once even if the same cell
is needed for two operands, or for an operand and the output. -/
theorem supported_patch [Fintype ι] (g : ι → Fin 2048) :
    supported P (patch C P g) :=
  fun J h => respects_patch C J P h g

theorem on_books {α β : Type} [Fintype α] (B : α → β) (e : β → Prop)
    (F G : α → ℝ)
    (local_eq : ∀ b, e b →
      (𝔼 a, flag (B a = b) * F a) = 𝔼 a, flag (B a = b) * G a) :
    (𝔼 a, flag (e (B a)) * F a) = 𝔼 a, flag (e (B a)) * G a := by
  let s := Finset.univ.image B
  have disintegrate (H : α → ℝ) :
      (𝔼 a, flag (e (B a)) * H a) = ∑ b ∈ s, flag (e b) * 𝔼 a, flag (B a = b) * H a := by
    simp only [Finset.mul_expect]
    rw [←Finset.expect_sum_comm]
    refine Finset.expect_congr rfl fun a _ => ?_
    have hm : B a ∈ s := Finset.mem_image_of_mem B (Finset.mem_univ a)
    rw [Finset.sum_eq_single_of_mem (B a) hm]
    · rw [flag_true rfl,one_mul]
    intro b _ hb
    rw [flag_false (Ne.symm hb),zero_mul,mul_zero]
  rw [disintegrate,disintegrate]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases h : e b
  · rw [local_eq b h]
  rw [flag_false h,zero_mul,zero_mul]
end Circuit.Pinned
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
