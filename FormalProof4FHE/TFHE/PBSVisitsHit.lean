module
public import FormalProof4FHE.TFHE.PBSVisitsMark
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Visits
open Double Triple.Dormant Hybrid
open Merge (Frame)
variable {n : ℕ} (t : Twiddles) (d : ℕ) (bits : Fin (n+1) → Bool) (rows : RowLaws stock)
variable {D : Type} (g : View n D) (bad : D → Prop)
variable (os : List Op) (o : Op) (x : Hybrid.Base n) (W : SwitchMasks)
local notation "P" => stockLaw rows (n+1)
local notation "F" => fun l => Measure.real P (Set.ofPred (Tilt.failure bits t d l))
variable (p q r : ℕ) (tail : List Op)
local notation "N" => (tail++os)
local notation "e" => enters t d bits g
local notation "u" => mark t bits g

/-- A single indicator that records the visit at most once, even if
the ciphertext is used repeatedly or an entire execution cycles. -/
def hit (i : D) : List Op → Prop
  | [] => False
  | a::l => hit i l ∨ e (l++os) a x W ∧ u (l++os) a x W = i

theorem occurred (i : D) (hh : hit t d bits g os x W i tail) :
    seen t bits g x W i N := by
  induction tail with
  | nil => exact False.elim hh
  | cons a l ih =>
    rcases hh with h|h
    · exact Or.inl (ih h)
    exact Or.inr h.2

theorem disjoint_hit (i : D) (h : hit t d bits g os x W i tail)
    (he : e N o x W ∧ u N o x W = i) : False :=
  he.1.2 (he.2.symm ▸ occurred t d bits g os x W tail _ h)

theorem indicator (i : D) :
    flag (hit t d bits g os x W i (o::tail)) =
      flag (hit t d bits g os x W i tail) + flag (e N o x W ∧ u N o x W = i) := by
  rw [hit]
  by_cases h : hit t d bits g os x W i tail
  · rw [flag_true (Or.inl h),flag_true h,flag_false (disjoint_hit t d bits g os o x W tail i h),
      add_zero]
  rw [flag_false h,zero_add,or_iff_right h]

def actual (i : D) := Hybrid.mean rows fun y : Hybrid.Base n =>
  𝔼 V, flag (hit t d bits g os y V i tail)

def added (i : D) := Occupancy.prob rows (g os o) (e os o)
    (Occupancy.current t bits os o) i

theorem actual_nil (i : D) : actual t d bits rows g os [] i = 0 := by
  simp only [actual,hit,flag_false (fun h : False => h),Fintype.expect_const]
  exact Occupancy.mean_zero _ _

theorem actual_step (i : D) : actual t d bits rows g os (o::tail) i =
    actual t d bits rows g os tail i + added t d bits rows g N o i := by
  simp only [actual,indicator,Finset.expect_add_distrib,Hybrid.mean_add]
  rfl
end Circuit.Visits
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
