module
public import FormalProof4FHE.TFHE.PBSAggregateError
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Aggregate
open Triple.Dormant Energy
variable (rows : RowLaws stock) (q : ℚ) (s : Setup stock) (t : Twiddles) (R : RingTape) (v : Vector) (j : Fin 2048)

def extreme (r : RowWords) :=
  let p := reference s v j (keyErrors r) t
  ¬ heavy p R ∧ ∀ x : Tape stock, x none = 0 → raw x = r →
    1/8 - (q:ℝ) ≤ |brValue p R x|

theorem fixed_tail {bits : ℕ} (ok : fits bits q proxy = true) :
    (Measure.pi (rowLaw rows)).real (Set.ofPred (extreme q s t R v j)) ≤ 1/2^(bits+1) := by
  rw [← (raw_law rows).measureReal_eq (p := extreme q s t R v j) ((Set.to_countable _).measurableSet)]
  have h : HasLaw (fun x : Tape stock => x none) (Measure.dirac 0) (Native.keyLaw rows) :=
    drawLaw (ν := Measure.dirac 0) rows none
  have hz : ∀ᵐ x ∂Native.keyLaw rows, x none = 0 := by
    rw [← ae_map_iff h.aemeasurable (p := fun z => z = 0) (by simp),h.map_eq]
    simp
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)).trans ((controlled (withRing (pilot s v) R) t
    (center s v j) positive (Measure.dirac 0) rows bits ok).trans (by rw [show bits+2 = (bits+1)+1 by omega,pow_succ]; exact le_of_eq (by ring)))
  filter_upwards [hz] with x hx
  intro he
  have hc := he.1
  have hb := he.2 x hx rfl
  rw [raw_eq x hx] at hc hb
  exact ⟨hb,hc⟩


def issue (a : ℚ) (p : Trial) (U : RingTape) :=
  (a:ℝ) ≤ |Direct.score p U| ∨ heavy p U

theorem issue_eq (a : ℚ) (r : RowWords) {w : Vector} {p p' : Trial}
    (hp : Represents s t r w p) (hq : Represents s t r w p') (hc : cell p = cell p') :
    (issue a p R ↔ issue a p' R) ∧ (heavy p R ↔ heavy p' R) := by
  have ha := hp.mask.trans hq.mask.symm
  have hk := hp.key.trans hq.key.symm
  have hs (i old u) : p.step i old u = p'.step i old u :=
    (hp.step i old u).trans ((advance_eq s t r p.addr p'.addr ha hk i old u).trans
      (hq.step i old u).symm)
  obtain ⟨he,hd⟩ := congr_trace p p' R (hp.lut.trans hq.lut.symm) hc ha hk
    (hp.high.trans hq.high.symm) hs
  unfold issue heavy
  rw [he,hd]
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem issue_bound (r : RowWords) {l : Limits} (hk : FitsKey l s) (ha : ActiveKey s) :
    (𝔼 U, flag (issue l.wide (reference s v j (keyErrors r) t) U)) ≤ 1/2^52 + 6/2^70 := by
  let p := reference s v j (keyErrors r) t
  have hp : FitsKey l p.s := ⟨hk.low,hk.high⟩
  have hu : ActiveKey p.s := ha
  have hh := add_le_add (p.wide_projection hp) (heavy_bound p hu)
  rw [← Finset.expect_add_distrib] at hh
  refine le_trans ?_ hh
  apply Finset.expect_le_expect
  exact fun _ _ => flag_union id

end Aggregate
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
