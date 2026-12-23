module
public import FormalProof4FHE.TFHE.PBSCoupledLaw
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Coupled
open Triple.Dormant Energy

variable (q : Certificate) (s : Setup stock) (t : Twiddles) (v : Vector) (j : Fin 2048)
  (rows : RowLaws stock)

def badPath (p : Trial) (R : RingTape) :=
  (∃ k, p.omitted k (p.state R k.val)) ∨ Aggregate.heavy p R

def discarded (R : RingTape) (r : RowWords) :=
  badPath (reference s v j (keyErrors r) t) R

theorem discard_bound (ha : ActiveKey s) :
    (𝔼 R, (rowDist rows).real (Set.ofPred (discarded s t v j R))) ≤ 1/2^61 + 6/2^70 := by
  apply avg_flag _ _ (by positivity)
  intro r
  let p := reference s v j (keyErrors r) t
  have hk : ActiveKey p.s := ha
  have hb := add_le_add (Aggregate.rare p) (Aggregate.heavy_bound p hk)
  rw [← Finset.expect_add_distrib] at hb
  exact (Finset.expect_le_expect fun R _ => flag_union id).trans hb

def large (d : ℕ) (p : Trial) (R : RingTape) (r : RowWords) :=
  ∀ x : Tape stock, x none = 0 → raw x = r →
    (residual d:ℝ) ≤ |brValue p R x + Direct.score p R|

def extreme (d : ℕ) (R : RingTape) (r : RowWords) :=
  large d (reference s v j (keyErrors r) t) R r

theorem preserve {r : RowWords} {p p' : Trial} (hp : Represents s t r v p)
    (hq : Represents s t r v p') (hc : cell p = cell p') (d : ℕ) (R : RingTape)
    (hl : large d p R r) : large d p' R r := by
  have ha := hp.mask.trans hq.mask.symm
  have hk := hp.key.trans hq.key.symm
  have hs (i old u) : p.step i old u = p'.step i old u :=
    (hp.step i old u).trans ((advance_eq s t r p.addr p'.addr ha hk i old u).trans
      (hq.step i old u).symm)
  have he := (congr_trace p p' R (hp.lut.trans hq.lut.symm) hc ha hk
    (hp.high.trans hq.high.symm) hs).1
  intro x hx hr
  rw [← he,← (same_path s t r hp hq hc R x).1]
  exact hl x hx hr

theorem pilot_stable : stable (pilot s v) (center s v j) :=
  fun x => (pilot_mask s v j x).trans (pilot_mask s v j 0).symm

theorem almost_zero : ∀ᵐ x ∂Native.keyLaw rows, x none = 0 := by
  have h : HasLaw (fun x : Tape stock => x none) (Measure.dirac 0) (Native.keyLaw rows) :=
    drawLaw (ν := Measure.dirac 0) rows none
  rw [← ae_map_iff h.aemeasurable (p := fun z => z = 0) (by simp),h.map_eq]
  simp

end Coupled
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
