module
public import FormalProof4FHE.TFHE.PBSMarginBudget
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Margin
open Triple.Dormant Energy
open Circuit.Dyadic (Rate tilt maskUnit bodyUnit bodyCost mask_pos body_positive price)
open Spectral (powerOf)
variable {n d g l m z : ℕ} (Q : Quote d)

def enough_range (lo hi b : ℕ) : Bool :=
  decide (55 ≤ d ∧ d ≤ 256 ∧ hi ≤ 5517 ∧ usage Q ≤ 1/2^b ∧
    Folded.overhead hi ≤ lo * (1/2^b - usage Q))

theorem cover (hc : enough_range Q l m z) (hl : l ≤ g) (hg : g ≤ m) :
    fits Q true g (g * (1/2^z)) := by
  obtain ⟨h₀,hd,hn,hf,hb⟩ := of_decide_eq_true hc
  apply decide_eq_true
  rw [ite_eq_left rfl]
  refine ⟨h₀,hd,hg.trans hn,?_⟩
  have he := (Folded.mono hg).trans (hb.trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) (sub_nonneg.mpr hf)))
  rw [mul_sub] at he
  exact le_sub_iff_add_le.mp he

def enough_per (b : ℕ) : Bool := decide (55 ≤ d ∧ d ≤ 256 ∧ base Q 1 ≤ 1/2^b)

theorem per (h : enough_per Q z) (hl : 1 ≤ g) (hg : g ≤ 1356) :
    fits Q false g (g * (1/2^z)) := by
  obtain ⟨h₀,hd,hb⟩ := of_decide_eq_true h
  apply decide_eq_true
  simp only [Bool.false_eq_true,ite_false]
  refine ⟨h₀,hd,hg,le_trans ?_ (mul_le_mul_of_nonneg_left hb (by positivity))⟩
  unfold base overhead
  push_cast
  have hl' : (1:ℚ) ≤ g := by exact_mod_cast hl
  simp only [mul_add,one_mul]
  exact add_le_add (add_le_add (le_mul_of_one_le_left (by positivity) hl')
    (add_le_add (add_le_add (le_mul_of_one_le_left (by positivity) hl') le_rfl) le_rfl)) le_rfl

variable (bits : Fin (n+1) → Bool) (laws : RowLaws stock) (t : Twiddles)

theorem nil (h : 55 ≤ d) (o : List Op) (he : o.length = 0) :
    (stockLaw laws (n+1)).real (Set.ofPred (Tilt.failure bits t d o)) = 0 := by
  rw [List.length_eq_zero_iff.mp he]
  have hu : Set.ofPred (Tilt.failure bits t d []) = ∅ :=
    Set.eq_empty_of_forall_notMem fun v hv => Tilt.missed bits t h [] v hv
  rw [hu,measureReal_empty]

theorem sharing (h : enough_per Q z) (o : List Op)
    (hg : (Cone.distinct n o).length ≤ 1356) :
    (stockLaw laws (n+1)).real (Set.ofPred (Tilt.failure bits t d o)) ≤
      (Cone.distinct n o).length * (1/2^z) := by
  by_cases he : (Cone.distinct n o).length = 0
  · have hd := (of_decide_eq_true h).1
    refine (measureReal_mono (fun v hv => Tilt.compact bits t hd o v hv)).trans ?_
    exact (nil bits laws t hd _ he).le.trans (by positivity)
  have hp := enough Q bits laws t (per Q h (by omega) hg) o le_rfl
  push_cast at hp
  exact hp

theorem interval (hc : enough_range Q 1 l z) (hf : enough_range Q (l+1) m z)
    (os : List Op) (h : Fiber.linked os) (hg : os.length ≤ m) :
    (stockLaw laws (n+1)).real (Set.ofPred (Tilt.failure bits t d os)) ≤
      os.length * (1/2^z) := by
  by_cases he : os.length = 0
  · rw [nil bits laws t (of_decide_eq_true hc).1 _ he,he,Nat.cast_zero,zero_mul]
  have hb : fits Q true os.length (os.length*(1/2^z)) := by
    by_cases hl : os.length ≤ l
    · exact cover Q hc (by omega) hl
    exact cover Q hf (by omega) hg
  have hp := enough_link Q bits laws t hb os h le_rfl
  push_cast at hp
  exact hp
end Circuit.Margin
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
