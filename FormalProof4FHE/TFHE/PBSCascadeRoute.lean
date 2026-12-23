module
public import FormalProof4FHE.TFHE.PBSPriorityJoint
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Cascade
open Double Triple.Dormant Fiber Priority
variable (a k : ℕ) (s : Setup stock) (t : Twiddles) (input : ℕ → Cipher) (r : RowWords)
    (R : RingTape)
local notation "C" => fun W => prior s t input (R,W,r)

/-- Only operations after the first a are required to read the
preceding result. The list stores the most recent operation first. -/
def route (a : ℕ) : List Op → Prop
  | [] => True
  | o::os => route a os ∧ (os.length < a ∨ readsLast o)

theorem single (os : List Op) (hl : Fiber.linked os) : route 1 os := by
  induction os with
  | nil => trivial
  | cons o os ih => exact ⟨ih hl.2,hl.1.imp_left fun h => by rw [h];decide⟩

theorem easy (os : List Op) (h : os.length ≤ a) : route a os := by
  induction os with
  | nil => trivial
  | cons o os ih =>
    rw [List.length_cons] at h
    exact ⟨ih (by omega),Or.inl h⟩

theorem extend (os l : List Op) (h : os.length ≤ a) (hl : Frontier.continues l) :
    route a (l++os) := by
  induction l with
  | nil => exact easy _ _ h
  | cons o l ih => exact ⟨ih hl.2,Or.inr hl.1⟩

/-- The smaller of k and the available number of requests suffices
for the list cover. The comparison uses the inclusive threshold k. -/
def stall (j : ℕ) (cs : List Cipher) (x : Cipher) :=
  height cs ≤ j ∧ (Priority.reduce cs).stuck x

theorem menu_bound : Covered (width k) (stall k) := by
  intro cs
  by_cases h : height cs ≤ k
  · exact Priority.menu _ (Priority.record (Priority.reduce cs).chosen)
      (fun x y hx hy he => exact_record cs x y hx.2 hy.2 he)
      (record_size _ ((Priority.valid cs).1.trans h))
  exact ⟨0,fun x hx => False.elim (h hx.1)⟩

def count : List Cipher → ℝ
  | [] => 0
  | x::cs => count cs + flag (a ≤ cs.length ∧ Priority.ready cs ∧ stall k cs x)

def doubleCount (cs : List Cipher) := count a k cs * (count a k cs - 1)

theorem integral (cs : List Cipher) : count a k cs = 0 ∨ 1 ≤ count a k cs := by
  induction cs with
  | nil => exact Or.inl rfl
  | cons x cs ih =>
    rw [count,flag]
    split
    · right
      rcases ih with h|h <;> linarith
    simpa only [add_zero]

theorem count_nn (cs : List Cipher) : 0 ≤ count a k cs :=
  (integral a k cs).elim (fun h => h.ge) (zero_le_one.trans ·)

theorem double_nn (cs : List Cipher) : 0 ≤ doubleCount a k cs := by
  unfold doubleCount
  rcases integral a k cs with h|h
  · simp [h]
  exact mul_nonneg (count_nn _ _ _) (sub_nonneg.mpr h)
end Circuit.Cascade
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
