module
public import FormalProof4FHE.TFHE.PBSFiberGenerator
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Fiber
open Double Triple.Dormant

abbrev Labels := Fin 846 → ZMod 2

set_option exponentiation.threshold 1024 in
theorem card_labels : Fintype.card Labels = 2^846 := by
  rw [Fintype.card_fun,ZMod.card,Fintype.card_fin]

theorem vanished (cs : List Cipher) (x : Cipher) (h : ¬ Free ⟨cs,x⟩) :
    ∀ d, nullOn cs d → bitRow x d = 0 :=
  fun d hd => not_not.mp fun hn => h (free_of_odd cs x d hd hn)

theorem targets_exist (cs : List Cipher) :
    ∃ T : Labels → Pattern, cs.length ≤ 846 → ∀ x, ¬ Free ⟨cs,x⟩ → ∃ i, pattern x = T i := by
  classical
  by_cases hn : cs.length ≤ 846
  · obtain ⟨E,hE⟩ := probes cs 846 hn
    let P := fun (v : Labels) (x : Cipher) => ¬ Free ⟨cs,x⟩ ∧ ∀ j, bitRow x (E j) = v j
    let rep := fun v => if h : ∃ x, P v x then h.choose else (0 : Cipher)
    have hr (v) (h : ∃ x, P v x) : P v (rep v) := by
      rw [show rep v = h.choose by simp [rep,h]]
      exact h.choose_spec
    refine ⟨fun v => pattern (rep v),fun _ x hx => ?_⟩
    let v : Labels := fun j => bitRow x (E j)
    obtain ⟨hy,hf⟩ := hr v ⟨x,hx,fun _ => rfl⟩
    have hh : ∀ d, bitRow x d - bitRow (rep v) d = 0 := by
      apply hE (fun d => bitRow x d - bitRow (rep v) d)
      · intro d e u
        dsimp only
        rw [bit_adjust,bit_adjust]
        ring
      · intro d hd
        rw [vanished cs x hx d hd,vanished cs _ hy d hd,sub_zero]
      intro j
      exact sub_eq_zero.mpr (hf j).symm
    exact ⟨v,funext fun i => funext fun r => sub_eq_zero.mp (hh (lowSlot i r))⟩
  exact ⟨0,fun h => False.elim (hn h)⟩

def targets (cs : List Cipher) := (targets_exist cs).choose

theorem caught (cs : List Cipher) (hn : cs.length ≤ 846) (x : Cipher)
    (h : ¬ Free ⟨cs,x⟩) : ∃ i, pattern x = targets cs i :=
  (targets_exist cs).choose_spec hn x h

end Circuit.Fiber
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
