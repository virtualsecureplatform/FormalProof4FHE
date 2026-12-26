module
public import FormalProof4FHE.TFHE.PBSLevelSevenPaths
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.LevelSeven
open Double Triple.Dormant Transcript Harmonic
open scoped Classical
open Letters (Alphabet)

variable (L R : List C) (z : Pos)

theorem swap (a b : C) :
    paths (a::b::L) z = paths (b::a::L) z := by
  simp only [paths]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
    rw [sub_right_comm]

theorem perm {L R : List C} (h : L.Perm R) : paths L z = paths R z := by
  induction h generalizing z with
  | nil => rfl
  | cons a _ ih =>
    rw [paths,paths]
    exact Finset.sum_congr rfl fun _ _ => ih _
  | swap a b l => exact swap _ _ _ _
  | trans _ _ ih hj => exact (ih _).trans (hj _)

theorem exchange : paths (L++R) z = paths (R++L) z :=
  perm z List.perm_append_comm

def opposite (L : List C) := L.map fun a => -a

theorem reverse_sign : paths (opposite L) (-z) = paths L z := by
  induction L generalizing z with
  | nil => simp [opposite,paths]
  | cons a L ih =>
    rw [show opposite (a::L) = -a :: opposite L from rfl,paths,paths]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [flip,show -z - -mark a i = -(z - mark a i) by abel,ih]

theorem sum_left (a : C) :
    paths (L++a::R) z = ∑ i, paths (L++R) (z-mark a i) := by
  rw [exchange,List.cons_append,paths]
  exact Finset.sum_congr rfl fun _ _ => exchange _ _ _

theorem split :
    paths (L++R) z = ∑ w, paths L w * paths R (z-w) := by
  induction R generalizing z with
  | nil =>
    rw [List.append_nil,Finset.sum_eq_single z]
    · simp [paths]
    · intro w _ hw
      simp [paths,sub_ne_zero.mpr (Ne.symm hw)]
    simp
  | cons a R ih =>
    rw [sum_left]
    simp only [ih,paths,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [sub_right_comm]

def collision (L : List C) := paths (L++opposite L) 0

theorem squares : collision L = ∑ w, paths L w ^ 2 := by
  simp only [collision,split,zero_sub,reverse_sign,sq]

theorem translate : (∑ w, paths R (z-w)^2) = collision R := by
  rw [squares]
  exact Equiv.sum_comp (Equiv.subLeft z) (fun w => paths R w ^ 2)

theorem join {M : ℕ} (hl : collision L ≤ M) (hr : collision R ≤ M) :
    paths (L++R) z ≤ M := by
  rw [split]
  have he := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (paths L) (fun w => paths R (z-w))
  rw [←squares,translate] at he
  exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Nat.zero_le _)
    (he.trans ((Nat.mul_le_mul hl hr).trans_eq (sq M).symm))

def dil (a : C) : Pos →+ Pos where
  toFun w := (a*w.1,a*w.2)
  map_zero' := by simp
  map_add' x y := by ext <;> simp [mul_add]

theorem digit (a b : C) (i : Alphabet) :
    mark (a*b) i = dil a (mark b i) := by
  fin_cases i <;> simp [mark,dil]

theorem weighted (a : C) :
    paths (L.map (a*·) ++ R) z = ∑ w, paths L w * paths R (z - dil a w) := by
  induction L generalizing z with
  | nil =>
    rw [Finset.sum_eq_single 0]
    · simp [paths]
    · intro w _ hw
      simp [paths,hw]
    simp
  | cons b L ih =>
    simp only [List.map_cons,List.cons_append,paths,ih,Finset.sum_mul]
    rw [Finset.sum_comm (f := fun w i => paths L (w-mark b i) * paths R (z-dil a w))]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Fintype.sum_equiv (Equiv.addRight (mark b i)) _ _ fun w => ?_
    simp only [Equiv.coe_addRight,add_sub_cancel_right,digit,map_add]
    rw [←sub_sub,sub_right_comm]
end Circuit.LevelSeven
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
