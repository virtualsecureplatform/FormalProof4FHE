module
public import FormalProof4FHE.HasteBoots.WhirPooledReplay
public import FormalProof4FHE.HasteBoots.WhirPooledAverage

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirPooledRange

open InputIndexedOracle MeasureTheory
open WhirHonestStreamPrice (cap)
open WhirHonestStreamProfile (Profile)
open WhirPooledWitness (Scan Covers)
open WhirPooledPrice (allowance combined)
open WhirPooledAverage (unitCost mean)
noncomputable section

def slope : ENNReal := 9975 / 10000 / 2^128
def margin (W : ℕ) := (W : ENNReal) / 2^201

/-- The extra pass is charged only on a selected forgery. Move that
probability term to the left before integrating over registrations. -/
theorem absorb (W : ℕ) (e m : ENNReal) (he : e ≠ ⊤) (hm : m ≠ ⊤)
    (h : e ≤ allowance (W+cap) + (m + cap * e) * combined) :
    e ≤ 13 * unitCost + margin W + m * slope := by
  have a := ENNReal.toReal_mono (by unfold allowance combined; finiteness) h
  unfold combined allowance at a
  unfold unitCost margin slope
  rw [← ENNReal.toReal_le_toReal he (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add,ENNReal.toReal_div,ENNReal.toReal_pow,
    ENNReal.toReal_one,ENNReal.toReal_ofNat,ENNReal.toReal_natCast,ENNReal.toReal_mul] at a ⊢
  have b : 0 ≤ m.toReal := ENNReal.toReal_nonneg
  have c : 0 ≤ (W : ℝ) := Nat.cast_nonneg _
  norm_num [cap] at a ⊢
  linarith only [a,b,c]

theorem online (W : ℕ) (hi : W ≤ 2^128) (r : Profile)
    (parse : Input → Option WhirPbsCase.Request)
    (size : r.n ≤ 2^22) (p : Scan r) (D : World → ℕ) (hit : World → Prop)
    (sim : ∀ w, Covers r parse p w (D w) (hit w))
    (md : Measurable D) (fits : ∀ w, D w ≤ W) :
    law {w | hit w} ≤ 13 * unitCost + margin W + mean law D * slope := by
  have le : mean law D ≤ (W : ENNReal) :=
    (WhirPooledAverage.mono law (F := fun _ => W) fits).trans (by simp [mean])
  refine (measure_mono (show {w | hit w} ⊆ WhirPooledReplay.event r p hit from
    fun _ h => Or.inl h)).trans ?_
  exact absorb W _ _ (by finiteness) (ne_top_of_le_ne_top (by finiteness) le)
    (WhirPooledReplay.bounded r parse p D hit sim W md hi size fits)

end
end FormalProof4FHE.HasteBoots.WhirPooledRange
