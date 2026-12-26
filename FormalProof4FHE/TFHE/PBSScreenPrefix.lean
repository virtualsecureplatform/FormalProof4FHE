module
public import FormalProof4FHE.TFHE.PBSScreenProgram
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Screen
open Triple.Dormant
variable (t : Twiddles) (d : ℕ)
variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock)
variable (os : List Op) (o : Op)
local notation "F" => fun b => Measure.real (stockLaw rows (n+1)) (Set.ofPred (Tilt.failure bits t d b))

theorem short (n : ℕ) (os : List Op) (o : Op) (hg : os.length < 2505) :
    paid n os o := by
  have he : (o::os).length ≤ 2505 := hg
  simp only [paid,covers,single,decide_eq_true he,Bool.true_or]

theorem linked (n : ℕ) (os : List Op) (o : Op)
    (hl : Fiber.linked (o::os)) (hg : os.length < 5297) :
    paid n os o := by
  have he : (o::os).length ≤ 5297 := hg
  have hc := (Accept.consecutive_iff _).mpr hl
  simp only [paid,covers,single,decide_eq_true he,hc,Bool.true_and,Bool.or_true,
    Bool.true_or]

theorem mixed (n : ℕ) (os : List Op) (o : Op)
    (ha : Accept.branches (o::os) ≤ 1994) (hg : os.length < 5290) :
    paid n os o := by
  have he : (o::os).length ≤ 5290 := hg
  simp only [paid,covers,single,decide_eq_true (And.intro he ha),Bool.or_true,Bool.true_or]

theorem countStep {k l a : ℕ} (h : a ≤ l-k) (hg : ¬l < k) :
    a+1 ≤ l+1-k := by omega

theorem start (n : ℕ) (os : List Op) : count n os ≤ os.length - 2505 := by
  induction os with
  | nil => simp [count]
  | cons a b ih =>
    rw [count,List.length_cons]
    split
    · exact ih.trans (Nat.sub_le_sub_right (Nat.le_succ _) _)
    next h => exact countStep ih (mt (short n b a) h)

theorem serial (n : ℕ) (os : List Op) (hl : Fiber.linked os) :
    count n os ≤ os.length - 5297 := by
  induction os with
  | nil => simp [count]
  | cons a b ih =>
    have hb := ih hl.2
    rw [count,List.length_cons]
    split
    · exact hb.trans (Nat.sub_le_sub_right (Nat.le_succ _) _)
    next h => exact countStep hb (mt (linked n b a hl) h)
end Circuit.Screen
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
