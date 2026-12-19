module
public import FormalProof4FHE.TFHE.PBSEdgeDirection
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Edge
open Triple.Dormant Double Fiber
theorem alternatives (p q : Trial) (i : RoundIdx)
    (h : equalDigits p q i (firstAcc positive p.addr) (firstAcc positive q.addr)) :
    (angle p.addr i - angle q.addr i) % 2048 = 0 ∨
      (angle p.addr i + angle q.addr i) % 2048 = 0 := by
  apply signed (r := start p.addr) (s := start q.addr)
  intro j
  refine unambiguous (small_delta _ _ _) (small_delta _ _ _) (form p.addr i j) (form q.addr i j) ?_
  rw [←signedDigit_sum,←signedDigit_sum]
  refine Finset.sum_congr rfl fun r _ => congrArg (· * Words.gadget 6 3 r) ?_
  exact congrFun (h (true,r)) j

theorem nonzero {a : AddressData stock} {i : RoundIdx} {old : Stored}
    (h : Live a i old) : angle a i % 2048 ≠ 0 := by
  intro e
  obtain ⟨z,j,h⟩ := h
  exact h (by simp only [digits,decompose,diff_trivial a i old e,Pi.zero_apply,
    signedDigit_zero _ _ (by decide : stock.levels * stock.bgBits ≤ 32)])

def θ (u : Vector) (i : RoundIdx) := nearest (u i).val 5
def earlier (u : Vector) (k : RoundIdx) := ∃ i : RoundIdx, i < k ∧ θ u i % 2048 ≠ 0
def first (u : Vector) (k : RoundIdx) := ¬earlier u k ∧ θ u k % 2048 ≠ 0

theorem angle_ref (s : Setup stock) (t : Twiddles) (r : RowWords) (v : Vector)
    (i : Fin 2048) (k : RoundIdx) :
    angle (refTrial s t r v i).addr k = θ v k := by
  have h : (refTrial s t r v i).addr.mask = lift v := pilot_mask _ _ _ _
  rw [angle,h]
  rfl

theorem has_started (s : Setup stock) (t : Twiddles) (r : RowWords) (v : Vector)
    (i : Fin 2048) (k : RoundIdx) :
    (refTrial s t r v i).started k.val ↔ earlier v k := by
  constructor
  · rintro ⟨l,hl,h⟩
    exact ⟨l,hl,by rw [←angle_ref s t r v i];exact nonzero h⟩
  rintro ⟨l,hl,h⟩
  refine ⟨l,hl,initial_live _ _ ?_⟩
  rw [angle_ref]
  exact h

theorem unique {v : Vector} {k l : RoundIdx} (hk : first v k) (hl : first v l) : k = l :=
  le_antisymm (le_of_not_gt fun h => hk.1 ⟨l,h,hl.2⟩) (le_of_not_gt fun h => hl.1 ⟨k,h,hk.2⟩)
end Circuit.Edge
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
