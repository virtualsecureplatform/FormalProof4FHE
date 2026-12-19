module
public import FormalProof4FHE.TFHE.PBSCapacityCode
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Capacity
open Double Triple.Dormant Fiber

open Classical in
def count (P : Record → Prop) : List Cipher → ℕ
  | [] => 0
  | c::cs => (if P ⟨cs,c⟩ then 1 else 0) + count P cs

theorem exact_gain (cs : List Cipher) :
    gain cs = 14 * count Stride.Shiftable cs + 2 * count Free cs := by
  classical
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [gain,count,count,ih,value]
    by_cases h : Free ⟨cs,c⟩
    · have he := Stride.of_free _ h
      simp only [h,he,↓reduceIte]
      omega
    simp only [h,↓reduceIte]
    split <;> omega

theorem weighted (cs : List Cipher) :
    14 * count Stride.Shiftable cs + 2 * count Free cs ≤ 88256 := by
  have h := information cs
  rw [exact_gain,stock_capacity] at h
  exact h

theorem max_shifts (cs : List Cipher) : count Stride.Shiftable cs ≤ 6304 := by
  have h := weighted cs
  omega

theorem suffix (P : Record → Prop) (ys xs : List Cipher) :
    count P xs ≤ count P (ys ++ xs) := by
  induction ys with
  | nil => exact le_rfl
  | cons y ys ih =>
    rw [List.cons_append,count]
    exact ih.trans (Nat.le_add_left _ _)

theorem units (cs : List Cipher) (h : History.independent cs) : count Free cs = cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.length_cons,count,ite_eq_left h.1,ih h.2,Nat.add_comm]

variable (s : Setup stock) (t : Twiddles) (f : ℕ → Cipher) (w : Sample)

theorem all (os : List Op) (h : Signed.clear t s f w os) :
    count Stride.Shiftable (prior s t f w os) = os.length := by
  induction os with
  | nil => rfl
  | cons o os ih =>
    rw [prior,count,List.length_cons]
    have hh : Stride.Shiftable ⟨prior s t f w os,request s t f w os o⟩ := h.1
    rw [ite_eq_left hh,ih h.2,Nat.add_comm]

theorem limit (os : List Op) (h : Signed.clear t s f w os) : os.length ≤ 6304 := by
  rw [← all s t f w os h]
  exact max_shifts _

end Circuit.Capacity
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
