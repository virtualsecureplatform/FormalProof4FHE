module
public import FormalProof4FHE.TFHE.PBSTicketStream
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Ticket
open Triple.Dormant
open scoped ENNReal
variable (q : Table) (n : ℕ) (P : Batch n → Prop)

def misses := {x : Stream q n | P (render q n x)}.ncard

def total := Fintype.card (Stream q n)

theorem fraction :
    (stockLaw (rows q) n).real (Set.ofPred P) = (misses q n P:ℝ)/total q n := by
  rw [← exact_risk,measureReal_def,uniform,Measure.smul_apply,smul_eq_mul,
    Measure.count_apply_finite _ (Set.toFinite _),ENNReal.toReal_mul,ENNReal.toReal_inv,
    ENNReal.toReal_natCast,ENNReal.toReal_natCast,misses,Set.ncard_eq_toFinset_card,
    div_eq_inv_mul,total]

theorem count (a e : ℕ) :
    (stockLaw (rows q) n).real (Set.ofPred P) ≤ (a:ℝ)/2^e ↔
      misses q n P * 2^e ≤ a * total q n := by
  have hp : (0 : ℝ) < total q n := Nat.cast_pos.mpr Fintype.card_pos
  rw [fraction,div_le_div_iff₀ hp (by positivity)]
  exact_mod_cast Iff.rfl

theorem numbered {m d B : ℕ} (bits : Fin (m+1) → Bool)
    (t : Twiddles) (g : List Op) (h : Slope.checkProgram (m+1) d B g) :
    misses q (m+1) (Program.failure bits t d g) * 2^40 ≤ B * total q (m+1) :=
  (count q _ _ B 40).mp (Slope.sound bits (rows q) t B g h)
end Circuit.Ticket
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
