module
public import FormalProof4FHE.TFHE.PBSPivotSize
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Pivot
open Double Triple.Dormant Fiber

open Signed (Codes marks Fingerprint signed_slot)

def encode (U : Finset Col) (x : Cipher) : Data U := fun j =>
  ⟨pack (parts U j) (Direct.digit j.1 j.2 x), packing _ _ (Five.digit_range _ _ _)⟩

theorem agree {U : Finset Col} {x y : Cipher} (h : encode U x = encode U y) :
    ∀ j ∈ U, marks x (col j) = marks y (col j) := by
  rintro ⟨⟨i,r⟩,k⟩ hk
  change marks x (singleRow i r k 1) = marks y (singleRow i r k 1)
  rw [signed_slot,signed_slot]
  exact congrArg (fun t : ℤ => (t:Signed.Residue)) (Pivot.response (parts U (i,r)) _ _
    (Five.digit_range i r x) (Five.digit_range i r y)
    (congrArg Fin.val (congrFun h (i,r))) k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩))

/-- There are at most 4^2637 distinct signed responses at which a
stride-four shift can fail, for any history of length at most 4932. -/
theorem targets (cs : List Cipher) :
    ∃ T : Codes 2637 → Fingerprint,
      cs.length ≤ 4932 → ∀ x, ¬ Stride.Shiftable ⟨cs,x⟩ → ∃ i, marks x = T i := by
  classical
  by_cases hn : cs.length ≤ 4932
  · obtain ⟨U,hU,h⟩ := coordinates cs
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le ((count U (hU.trans hn)).trans_eq
      (Signed.card_codes 2637).symm)
    let P := fun i x => ¬ Stride.Shiftable ⟨cs,x⟩ ∧ e (encode U x) = i
    let rep := fun i => if h : ∃ x, P i x then h.choose else (0 : Cipher)
    have hr (i) (hp : ∃ x, P i x) : P i (rep i) := by
      rw [show rep i = hp.choose by simp [rep,hp]]
      exact hp.choose_spec
    refine ⟨fun i => marks (rep i),fun _ x hx => ?_⟩
    obtain ⟨hy,he⟩ := hr (e (encode U x)) ⟨x,hx,rfl⟩
    exact ⟨_,h x _ hx hy (agree (e.injective he.symm))⟩
  exact ⟨0,fun h => False.elim (hn h)⟩

def menu (cs : List Cipher) := (targets cs).choose

theorem listed (cs : List Cipher) (hn : cs.length ≤ 4932) (x : Cipher)
    (h : ¬ Stride.Shiftable ⟨cs,x⟩) : ∃ i, marks x = menu cs i :=
  (targets cs).choose_spec hn x h

end Circuit.Pivot
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
