module
public import FormalProof4FHE.TFHE.PBSHybridRotation
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Hybrid
open Triple.Dormant
open Merge (Frame)
open Response (attach)
open Shared.Circuit (push)
variable (t : Twiddles) (d : ℕ) (k : Response.Fixed)
variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock)
local notation "ν" => inputLaw rows (n+1)
local notation "μ" => Merge.keys rows

variable (os : List Op) (o : Op)

structure Room (d u : ℕ) : Prop where
  low : 42 ≤ d
  high : d ≤ width
  enough : (1/d:ℝ) + 1/width ≤ 2/u

theorem required_min (hd : 42 ≤ d) (i : ℕ) : 42 ≤ required d os i := by
  unfold required
  split
  · exact hd
  decide

theorem bound {u : ℕ} (h : Room d u) (ho : ¬computed os o) :
    (1/required d os o.1 : ℝ) + 1/required d os o.2 ≤ 2/u := by
  have hp : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d from lt_of_lt_of_le (by decide) h.low)
  have hw := one_div_le_one_div_of_le hp (show (d:ℝ) ≤ width by exact_mod_cast h.high)
  unfold required
  split
  next hl =>
    rw [ite_eq_right (show ¬o.2 < os.length from fun hr => ho ⟨hl,hr⟩)]
    exact h.enough
  rw [add_comm]
  split
  · exact h.enough
  exact (add_le_add_left hw _).trans h.enough

theorem mixed_margin {s : Setup stock} {i j : Bool} {a b : Cipher} {p q u : ℕ}
    (ha : Aggregate.close s p a i) (hb : Aggregate.close s q b j)
    (he : (1/p:ℝ)+1/q ≤ 2/u) :
    Within (Native.phase s (Native.combine .nand a b)) (Gate.nand.center i j) (2/u) := by
  obtain ⟨l, hl, el⟩ := ha
  obtain ⟨r, hr, er⟩ := hb
  refine ⟨Gate.nand.form.left*l + Gate.nand.form.right*r, ?_, ?_⟩
  · refine (Native.phase_combined s .nand a b).trans (Int.ModEq.trans
      (((hl.mul_left Gate.nand.form.left).add (hr.mul_left Gate.nand.form.right)).add_right _) ?_)
    unfold Gate.center
    ring_nf
    exact Int.ModEq.refl _
  push_cast
  rw [add_div,mul_div_assoc,mul_div_assoc]
  refine lt_of_le_of_lt (abs_add_le _ _) ?_
  norm_num [Gate.form,abs_mul]
  norm_num at el er he
  exact (add_lt_add el er).trans_le he
end Circuit.Hybrid
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
