module
public import FormalProof4FHE.TFHE.PBSSignedProbe
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Signed
open Double Triple.Dormant Fiber

set_option exponentiation.threshold 8192

abbrev Codes (k : ℕ) := Fin k → Residue
theorem card_codes (k : ℕ) : Fintype.card (Codes k) = 4^k := by
  rw [Fintype.card_fun,ZMod.card,Fintype.card_fin]

theorem marks_exist (k : ℕ) (cs : List Cipher) :
    ∃ T : Codes k → Fingerprint, cs.length ≤ k → ∀ x, ¬ Stride.Shiftable ⟨cs,x⟩ → ∃ i, marks x = T i := by
  classical
  by_cases hn : cs.length ≤ k
  · obtain ⟨E,hE⟩ := probe4 cs k hn
    let P := fun (v : Codes k) (x : Cipher) => ¬ Stride.Shiftable ⟨cs,x⟩ ∧ ∀ j, marks x (E j) = v j
    let rep := fun v => if h : ∃ x, P v x then h.choose else (0 : Cipher)
    have hr (v) (h : ∃ x, P v x) : P v (rep v) := by
      rw [show rep v = h.choose by simp [rep,h]]
      exact h.choose_spec
    refine ⟨fun v => marks (rep v),fun _ x hx => ?_⟩
    let v : Codes k := fun j => marks x (E j)
    obtain ⟨hy,hf⟩ := hr v ⟨x,hx,fun _ => rfl⟩
    have hh : ∀ d, marks x d - marks (rep v) d = 0 := by
      apply hE (fun d => marks x d - marks (rep v) d)
      · intro d e u
        dsimp only
        rw [marks_adjust,marks_adjust]
        ring
      · intro d hd
        rw [Signed.vanishes cs x hx d hd,Signed.vanishes cs _ hy d hd,sub_zero]
      intro j
      exact sub_eq_zero.mpr (hf j).symm
    exact ⟨v,funext fun d => sub_eq_zero.mp (hh d)⟩
  exact ⟨0,fun h => False.elim (hn h)⟩

def menu (k : ℕ) (cs : List Cipher) := (marks_exist k cs).choose

theorem listed {k : ℕ} (cs : List Cipher) (hn : cs.length ≤ k) (x : Cipher)
    (h : ¬ Stride.Shiftable ⟨cs,x⟩) : ∃ i, marks x = menu k cs i :=
  (marks_exist k cs).choose_spec hn x h

end Circuit.Signed
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
