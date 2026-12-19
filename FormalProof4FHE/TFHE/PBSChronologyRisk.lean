module
public import FormalProof4FHE.TFHE.PBSChronologyHit
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Chronology
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
variable {n d c : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)
set_option exponentiation.threshold 1024

theorem ordinary (hr : Coupled.Rate d c) (os : List Op) (o : Op) :
    (stockLaw rows (n+1)).real {v | ¬exceptional v.1 ∧ Coupled.fault d bits t os o v} ≤
      (2^(Cone.distinct n (o::os)).length-1)/2^299 + (c:ℝ)/2^50 := by
  obtain ⟨ps,p,hp,hl,he⟩ := Chronology.reduce n d os o
  have hh := (measureReal_union_le _ _).trans
    (add_le_add (rank_bound bits rows t (p::ps) hp) (hr bits rows t ps p))
  refine (measureReal_mono ?_).trans (hh.trans ?_)
  · exact fun v hv => Coupled.split d bits t ps p v hv.1 (he bits t v hv.2)
  exact add_le_add (div_le_div_of_nonneg_right
    (sub_le_sub (pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) hl) le_rfl)
    (by positivity)) le_rfl

def risk (g : ℕ) := 2^(g-249)
def cost (n : ℕ) : Route.Score := fun os o => risk (Cone.distinct n (o::os)).length

theorem risk_bound (g : ℕ) : ((2:ℝ)^g-1)/2^299 ≤ (risk g:ℝ)/2^50 := by
  have h : (2:ℝ)^g ≤ 2^(g-249)*2^249 := by
    rw [←pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  rw [risk,Nat.cast_pow,Nat.cast_ofNat]
  linarith only [h]

theorem sound (hr : Coupled.Rate d c) : Route.Sound n d c (cost n) := by
  intro b r t os o _
  rw [add_div,cost]
  exact (ordinary b r t hr os o).trans (add_le_add (risk_bound _) le_rfl)
end Circuit.Chronology
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
