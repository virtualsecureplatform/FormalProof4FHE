module
public import FormalProof4FHE.TFHE.PBSStairRecurrence
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Stair
open Triple.Dormant Nibble
/-- For thirteen earlier rows the four locations 12, 8, 4 and 0
supply successive base-16 digits of the final response. -/
def siteAt (i : Nibble.Stage) : ℕ := 12 - 4*i.val

def bump (i : Nibble.Stage) (j : ℕ) : Z := if siteAt i = j then 1 else 0

theorem amplification (i : Nibble.Stage) : acc (bump i) 13 = 16^i.val := by
  fin_cases i <;> decide +kernel

theorem bound (i : Nibble.Stage) : siteAt i < 13 := by unfold siteAt;omega

theorem unique : Function.Injective siteAt := by
  intro i j h
  unfold siteAt at h
  apply Fin.ext
  omega

theorem ready {L : HistoryLog} {c : Cipher} (h : realizes L 13) (hc : finalRow c 13) :
    Pinned.ready siteAt L 13 c := by
  refine ⟨fun i => some (siteAt i),fun i => directionOf (bump i),?_,?_,?_,?_,?_⟩
  · exact fun i _ hi => ⟨i,Option.some.inj hi⟩
  · exact fun _ _ _ hi hj => unique (Option.some.inj (hi.trans hj.symm))
  · intro i j hj
    rw [←Option.some.inj hj]
    exact bound i
  · intro i j hj
    rw [triangular h _ (by decide) j hj]
    simp only [bump,Option.some.injEq]
  intro i
  exact ⟨1,isUnit_one,by rw [hc,prescribed _ (by decide),amplification,mul_one]⟩

theorem separate {L : HistoryLog} {c : Cipher} (h : realizes L 13) (hc : finalRow c 13) :
    Pinned.ready siteAt L 13 c ∧
    ∀ d, Nibble.silent L 13 d → coeff c d = 0 :=
  ⟨ready h hc,no_shift h hc (by decide)⟩
end Circuit.Stair
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
