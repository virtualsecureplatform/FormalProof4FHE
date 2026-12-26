module
public import FormalProof4FHE.TFHE.PBSPinnedBudget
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

abbrev Test := List Op → Op → Book → Prop

def remainder (A : Test) :=
  Occupancy.addUp (fun l a => portion t d bits rows l a (fun b => ¬A l a b)) os

/-- The only uncovered runs are genuine first failures outside the
selected class. A failed linear test on a successful gate costs nothing. -/
def interval (A : Test) : Prop :=
  remainder t d bits rows os A ≤ (J) os ∧
    (J) os ≤ remainder t d bits rows os A + os.length * (1/2^r)

theorem sum_up (A : Test) (hd : 42 ≤ d)
    (h : ∀ l : List Op, l.length < os.length → ∀ a,
      Hybrid.initial + portion t d bits rows l a (A l a) ≤ 1/2^r) :
    interval t d bits rows os r A := by
  unfold interval remainder
  induction os with
  | nil =>
    have he : Set.ofPred (Tilt.failure bits t d []) = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ ⟨_,hi,_⟩ => Nat.not_lt_zero _ hi
    simp only [Occupancy.addUp,he,measureReal_empty,List.length_nil,Nat.cast_zero,zero_mul,
      add_zero,le_refl,and_self]
  | cons a l ih =>
    obtain ⟨hl,hu⟩ := charge t d bits rows l a r (A l a) hd
      (h l (Nat.lt_succ_self _) a)
    have hh := ih fun s hs => h s (Nat.lt_succ_of_lt hs)
    rw [Occupancy.addUp,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    refine ⟨(add_le_add hh.1 le_rfl).trans hl,hu.trans ?_⟩
    refine (add_le_add (add_le_add hh.2 le_rfl) le_rfl).trans ?_
    exact le_of_eq ((congrArg (· + 1/2^r) (add_right_comm _ _ _)).trans (add_assoc _ _ _))

theorem enough {A : Test} (h : interval t d bits rows os r A)
    (hr : remainder t d bits rows os A ≤ os.length * (1/2^40 - 1/2^r)) :
    (J) os ≤ os.length * (1/2^40) := by
  rw [mul_sub] at hr
  exact h.2.trans (le_sub_iff_add_le.mp hr)

def dynamic (m : ℕ) : Test := fun l a => within l a m

theorem adaptive_interval (m L : ℕ) (H : Hybrid.Budget d p q) (hr : r ≤ p)
    (hl : os.length ≤ L) (hc : (2048 * (L:ℝ))^m ≤ 2^(p-r)) :
    interval t d bits rows os r (dynamic m) := by
  refine sum_up t d bits rows os r _ H.low fun l h a => ?_
  exact power t d bits rows l a p q r H hr ((expense_le (lt_of_lt_of_le h hl) m).trans hc)
    (selected t d bits rows l a m H.low)

def fixed (plan : List Op → Op → ι → ℕ) : Test :=
  fun l a => passes l a (plan l a)

theorem fixed_interval [Fintype ι] (plan : List Op → Op → ι → ℕ)
    (H : Hybrid.Budget d p q) (hr : r ≤ p) (hc : cost ι ≤ 2^(p-r)) :
    interval t d bits rows os r (fixed plan) := by
  refine sum_up t d bits rows os r _ H.low fun l _ a => ?_
  exact power t d bits rows l a p q r H hr hc (named t d bits rows l a (plan l a) H.low)
end Circuit.Pinned
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
