module
public import FormalProof4FHE.TFHE.PBSPinnedPortion
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Pinned
open Triple.Dormant Nibble
open Hybrid (Registers)
variable (t : Twiddles) (d : ℕ)
variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock)
variable (os : List Op) (o : Op)
variable {ι : Type} (P : ι → ℕ)
open scoped Classical
variable (p q r : ℕ)
local notation "law" => stockLaw rows (n+1)
local notation "J" => fun l => Measure.real law (Set.ofPred (Tilt.failure bits t d l))

theorem power (H : Hybrid.Budget d p q) (hr : r ≤ p)
    {A : Book → Prop} {c : ℝ} (hc : c ≤ 2^(p-r)) (ha : accounted t d bits rows os o A c) :
    Hybrid.initial + portion t d bits rows os o A ≤ 1/2^r := by
  have hp : p ≤ Occupancy.exponent os o p q := by
    unfold Occupancy.exponent
    split
    · exact le_rfl
    exact H.finer
  have hm : c ≤ 2^(Occupancy.exponent os o p q-r) :=
    hc.trans (pow_le_pow_right₀ (by norm_num) (Nat.sub_le_sub_right hp r))
  have hb : 0 ≤ Hybrid.average t d bits rows os o := by
    unfold Hybrid.average Hybrid.price
    exact Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ => measureReal_nonneg
  refine le_trans (add_le_add le_rfl (le_trans ha (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hm (Hybrid.multiplier_pos os o)) hb))) ?_
  refine Occupancy.amplify r (hr.trans hp) (by unfold Hybrid.initial;positivity) ?_
  have hh := H.enough t bits rows os o
  unfold Occupancy.exponent
  split
  next h => rw [ite_eq_left h] at hh;exact hh
  next h => rw [ite_eq_right h] at hh;exact hh

theorem charge (A : Book → Prop) (hd : 42 ≤ d)
    (ha : Hybrid.initial + portion t d bits rows os o A ≤ 1/2^r) :
    (J) os + portion t d bits rows os o (fun b => ¬A b) ≤ (J) (o::os) ∧
    (J) (o::os) ≤ (J) os + portion t d bits rows os o (fun b => ¬A b) + 1/2^r := by
  have h := Occupancy.increment t d bits rows os o hd
  rw [partition t d bits rows os o A,←add_assoc] at h
  refine ⟨(le_add_of_nonneg_right (portion_nonneg t d bits rows os o A)).trans h.1,
    h.2.trans ?_⟩
  rw [add_assoc _ (portion _ _ _ _ _ _ A),add_comm _ Hybrid.initial]
  exact add_le_add le_rfl ha
end Circuit.Pinned
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
