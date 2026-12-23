module
public import FormalProof4FHE.TFHE.PBSPinnedSites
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

/-- Mass of actual guarded first misses in a class of histories. -/
def portion (A : Book → Prop) :=
  Hybrid.mean rows fun x : Hybrid.Base n =>
    𝔼 V, flag (first t d bits os o x V ∧ A (actual t bits os x V))

theorem portion_le {A B : Book → Prop} (h : ∀ b, A b → B b) :
    portion t d bits rows os o A ≤ portion t d bits rows os o B := by
  refine Hybrid.mean_le rows fun x => Finset.expect_le_expect fun V _ => monoFlag ?_
  exact fun ha => ⟨ha.1,h _ ha.2⟩

theorem portion_nonneg (A : Book → Prop) : 0 ≤ portion t d bits rows os o A := by
  unfold portion Hybrid.mean
  exact Finset.sum_nonneg fun _ _ => mul_nonneg measureReal_nonneg
    (Finset.expect_nonneg fun _ _ => flag_nonneg _)

theorem partition (A : Book → Prop) :
    Occupancy.target t d bits rows os o =
      portion t d bits rows os o (fun b => ¬A b) + portion t d bits rows os o A := by
  unfold portion Occupancy.target Occupancy.risk first
  rw [←Hybrid.mean_add]
  refine congrArg (Hybrid.mean rows) (funext fun x => ?_)
  rw [←Finset.expect_add_distrib]
  refine Finset.expect_congr rfl fun V _ => ?_
  by_cases h : A (actual t bits os x V)
  · simp only [h,not_true_eq_false,and_false,and_true,flag_false not_false,zero_add]
  simp only [h,not_false_eq_true,and_true,and_false,flag_false not_false,add_zero]

def accounted (A : Book → Prop) (c : ℝ) : Prop :=
  portion t d bits rows os o A ≤ c * Hybrid.multiplier os o * Hybrid.average t d bits rows os o

theorem account {A : Book → Prop} {c : ℝ}
    (h : ∀ x : Hybrid.Base n,
      (𝔼 V, flag (first t d bits os o x V ∧ A (actual t bits os x V))) ≤
        c * target t d bits os o x) : accounted t d bits rows os o A c := by
  refine le_trans (Hybrid.mean_le rows h) ?_
  unfold target
  rw [Hybrid.mean_mul,Hybrid.mean_mul,Hybrid.average_eq,mul_assoc]

theorem named [Fintype ι] (hd : 42 ≤ d) :
    accounted t d bits rows os o (passes os o P) (cost ι) :=
  account t d bits rows os o fun x => first_cost t d bits os o P x hd

theorem selected (m : ℕ) (hd : 42 ≤ d) :
    accounted t d bits rows os o (within os o m) (expense os.length m) :=
  account t d bits rows os o fun x => adaptive t d bits os o m x hd
end Circuit.Pinned
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
