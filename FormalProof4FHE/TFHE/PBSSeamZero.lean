module
public import FormalProof4FHE.TFHE.PBSRipplePhase
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Seam
open Double Triple.Dormant
variable (s : Setup stock) (t : Twiddles) (r : RowWords) (R : RingTape)

/-- A 16-bit address at the last rounded bin runs a row with zero
digits, even though the native index differs from that of a skipped row. -/
theorem idle (a : AddressData stock) (i : RoundIdx) (old : Stored)
    (h : angle a i % 2048 = 0) : ¬ Live a i old := by
  rintro ⟨⟨b,j⟩,k,hn⟩
  apply hn
  rw [Fourier.digits,diff_trivial a i old h]
  exact signedDigit_zero _ _ (by decide) j

theorem step (a b : AddressData stock) (hk : a.key = b.key)
    (i : RoundIdx) (old : Stored) (u : Block)
    (h : angle a i = angle b i ∨ angle a i % 2048 = 0 ∧ angle b i % 2048 = 0) :
    Primitive.advance t s (keyErrors r) a i old u =
    Primitive.advance t s (keyErrors r) b i old u := by
  rcases h with he|⟨ha,hb⟩
  · unfold angle at he
    have hd : Fourier.digits a i old = Fourier.digits b i old := by
      funext z
      simp only [Fourier.digits,difference,he]
    simp only [Primitive.advance,cmuxStep,backend,Numerical.backend,Library.numerical,
      Library.error,skip,hd,Fourier.digits,difference,he,hk]
    rfl
  rw [advance_idle _ _ _ _ _ _ _ (idle a i old ha),advance_idle _ _ _ _ _ _ _ (idle b i old hb)]
end Circuit.Seam
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
