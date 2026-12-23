module
public import FormalProof4FHE.TFHE.PBSPriorityStall
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Priority
open Double Triple.Dormant Fiber
open Pivot (Site Col Slot col)
open Signed (Fingerprint marks fourLinear)

set_option exponentiation.threshold 8192
def Covered (b : ℝ) (P : List Cipher → Cipher → Prop) :=
  ∀ cs, ∃ T : Fin ⌊b⌋₊ → Fingerprint, ∀ x, P cs x → ∃ i, marks x = T i

theorem menu {α : Type} [Fintype α] {b : ℝ}
    (P : Cipher → Prop) (f : Cipher → α)
    (h : ∀ x y, P x → P y → f x = f y → marks x = marks y)
    (hn : (Fintype.card α:ℝ) ≤ b) :
    ∃ T : Fin ⌊b⌋₊ → Fingerprint, ∀ x, P x → ∃ i, marks x = T i := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (β := Fin ⌊b⌋₊)
    ((Nat.le_floor hn).trans_eq (Fintype.card_fin _).symm)
  let Q := fun i x => P x ∧ e (f x) = i
  let rep := fun i => if u : ∃ x, Q i x then u.choose else (0 : Cipher)
  have hr (i) (hu : ∃ x, Q i x) : Q i (rep i) := by
    rw [show rep i = hu.choose by simp [rep,hu]]
    exact hu.choose_spec
  refine ⟨fun i => marks (rep i),fun x hx => ?_⟩
  obtain ⟨hy,he⟩ := hr (e (f x)) ⟨x,hx,rfl⟩
  exact ⟨_,h x _ hx hy (e.injective he.symm)⟩

def stalls (k : ℕ) (cs : List Cipher) (x : Cipher) :=
  height cs < k ∧ (reduce cs).stuck x

def blocked (k m : ℕ) (cs : List Cipher) (x : Cipher) :=
  k ≤ height cs ∧ cs.length ≤ m ∧ ¬Stride.Shiftable ⟨cs,x⟩

def width (k : ℕ) : ℝ := 2^5516 * (3/4)^(2758-k)
def spanSize (k m : ℕ) : ℝ := 2^m * (3/2)^(2758-k)

theorem short (k : ℕ) : Covered (width k) (stalls k) := by
  intro cs
  by_cases h : height cs < k
  · exact menu _ (record (reduce cs).chosen)
      (fun x y hx hy => exact_record cs x y hx.2 hy.2)
      (record_size _ ((valid cs).1.trans h.le))
  exact ⟨0,fun x hx => False.elim (h hx.1)⟩

theorem tall (k m : ℕ) (hk : k ≤ 2758) : Covered (spanSize k m) (blocked k m) := by
  intro cs
  by_cases h : k ≤ height cs ∧ cs.length ≤ m
  · obtain ⟨s,u,hs,hu,hc⟩ := choose cs
    exact menu _ (encode s u) (fun x y hx hy he => hc x y hx.2.2 hy.2.2 (agree he))
      (capacity _ _ hs (hu.trans h.2) h.1 hk)
  exact ⟨0,fun x hx => False.elim (h ⟨hx.1,hx.2.1⟩)⟩
end Circuit.Priority
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
