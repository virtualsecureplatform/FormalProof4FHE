module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionVerifyMix

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionVerifyLedger
open WhirGoldFour (K)
open WhirOtp (Term Terms)
open WhirGateLayout (Circuit book)
open WhirHonestNativeAllocation (equations gates)
open scoped Classical
noncomputable section

def Ordered (j : ℕ) (xs : Terms) :=
  (∀ t ∈ xs, j ≤ t.1 ∧ t.1 < equations) ∧ xs.Pairwise (fun u v => u.1 < v.1)

def evaluate (z : K) (xs : Terms) :=
  (xs.map fun t => z ^ (t.1+1) * t.2).sum

def binarySteps : ℕ → Terms → ℕ
  | _, [] => 0
  | j, t::xs => (if t.1 = j then 0 else (t.1 + 1 - j).size) + binarySteps (t.1+1) xs

theorem split {j : ℕ} {t : Term} {xs : Terms} (h : Ordered j (t::xs)) :
    j ≤ t.1 ∧ t.1 < equations ∧ Ordered (t.1+1) xs := by
  obtain ⟨now,rest⟩ := List.pairwise_cons.mp h.2
  exact ⟨(h.1 t (.head _)).1,(h.1 t (.head _)).2,
    fun y hy => ⟨now y hy,(h.1 y (.tail _ hy)).2⟩,rest⟩

theorem limits {j : ℕ} {xs : Terms} (le : j ≤ equations) (h : Ordered j xs) :
    j + xs.length ≤ equations ∧
    binarySteps j xs ≤ min (23 * xs.length) (equations - j) := by
  induction xs generalizing j with
  | nil => simp [binarySteps,le]
  | cons t xs ih =>
    obtain ⟨lo,hi,rest⟩ := split h
    obtain ⟨len,hb⟩ := ih (j := t.1 + 1) hi rest
    have small : (t.1+1-j).size ≤ 23 := Nat.size_le.mpr (by
      change t.1+1-j < 8388608
      change t.1 < 4194304 at hi
      omega)
    have budget : (t.1+1-j).size ≤ t.1+1-j := Nat.size_le.mpr Nat.lt_two_pow_self
    rw [binarySteps,List.length_cons]
    split_ifs <;> omega

theorem skipZero (z : K) (xs : Terms) :
    evaluate z (xs.filter fun t => decide (t.2 ≠ 0)) = evaluate z xs := by
  induction xs with
  | nil => rfl
  | cons t xs ih =>
    unfold evaluate at *
    simp only [List.filter_cons,decide_eq_true_eq]
    split
    · simp only [List.map_cons,List.sum_cons,ih]
    · rename_i h
      simp only [List.map_cons,List.sum_cons,ih,not_not.mp h,mul_zero,zero_add]

variable {n m : ℕ} (c : Circuit n m 11)
def entries := (List.ofFn fun i => (i.val,(c.equations i).constant)).filter
    (fun t => decide (t.2 ≠ 0))

theorem increasing (small : n ≤ equations) : Ordered 0 (entries c) := by
  refine ⟨?_,List.Pairwise.filter _ (List.pairwise_ofFn.mpr (fun _ _ lt => lt))⟩
  intro t ht
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp (List.mem_filter.mp ht).1
  exact ⟨Nat.zero_le _,lt_of_lt_of_le i.isLt small⟩

theorem exactValue (z : K) :
    evaluate z (entries c) = ((book c).bind 0 0).constant z := by
  rw [entries,skipZero,evaluate,List.map_ofFn,List.sum_ofFn]
  rfl

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionVerifyLedger
