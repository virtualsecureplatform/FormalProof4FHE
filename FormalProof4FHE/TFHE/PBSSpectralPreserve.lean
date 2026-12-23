module
public import FormalProof4FHE.TFHE.PBSSpectralRotate
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Spectral
open Triple.Dormant
variable (s : Setup stock) (t : Twiddles) (v : Vector) (j : Fin 2048)
def extreme (d : ℕ) (R : RingTape) (r : RowWords) :=
  large s d (reference s v j (keyErrors r) t) R r

theorem preserve {r : RowWords} {p p' : Trial} (hp : Represents s t r v p)
    (hq : Represents s t r v p') (hc : cell p = cell p') (d : ℕ) (R : RingTape)
    (hl : large s d p R r) : large s d p' R r := by
  have ha := hp.mask.trans hq.mask.symm
  have hk := hp.key.trans hq.key.symm
  have hs (i old u) : p.step i old u = p'.step i old u :=
    (hp.step i old u).trans ((advance_eq s t r p.addr p'.addr ha hk i old u).trans
      (hq.step i old u).symm)
  obtain ⟨he,hd⟩ := (congr_trace p p' R (hp.lut.trans hq.lut.symm) hc ha hk
    (hp.high.trans hq.high.symm) hs)
  intro x hx hr hw
  rw [← he,← (same_path s t r hp hq hc R x).1]
  exact hl x hx hr (by unfold within;rw [hd];exact hw)

def possible (s : Setup stock) (t : Twiddles) (R : RingTape) (r : RowWords)
    (i j : Bool) (v : Vector) (d : ℕ) : Prop :=
  ∃ k, extreme s t v (offsets i j s v k) d R r
end Circuit.Spectral
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
