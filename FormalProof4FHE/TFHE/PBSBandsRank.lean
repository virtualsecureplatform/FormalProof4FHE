module
public import FormalProof4FHE.TFHE.PBSBandsTotal
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Bands
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
open Chronology (graph)
variable {n : ℕ} (bits : Fin (n+1) → Bool) (t : Twiddles) (rows : RowLaws stock)
variable (os : List Op) {p q k K b e m u g d : ℕ}
local notation "G" => List.toFinset (graph n os)
local notation "P" => stockLaw rows (n+1)
local notation "F" => fun l => Measure.real P (Set.ofPred (Tilt.failure bits t d l))

def fits (k b e m : ℕ) :=
  decide (1 ≤ k ∧ k ≤ b-2 ∧ 26 ≤ e ∧ b+4*e ≤ 2639 ∧
    2*(m+1)*k + 45*m*m < m*(2*(b+1)+45))

theorem rank (h : (graph n os).Nodup) (hf : Frontier.fits G k b)
    (hc : fits k b e m) (hn : os.length ≤ 5517) :
    (P).real (Set.ofPred (Fiber.broke bits t os)) ≤
      (b-2:ℕ) * (1/2^e) + (AngleCount.discount:ℝ)*Leaf.balance os.length := by
  have hs : (G).card = os.length := by
    rw [List.toFinset_card_of_nodup h,Chronology.graph_length]
  obtain ⟨hk,hw,he,hb,hr⟩ := of_decide_eq_true hc
  have hh := mul_nonneg AngleCount.positive.le
    (show 0 ≤ Leaf.balance os.length from Parity.charge_nonneg _)
  refine Narrow.rank t bits rows os h (add_nonneg (by positivity) hh) ?_
  intro ρ _ _ v hv
  exact (total G hk hw (show FanIn.enough _ _ 44 m from hr) he hb
    (FanIn.order os n) (Frontier.covered _ hf hw (by omega)) (hs.trans_le hn) v hv).trans
    (last hs.le)

def ticket (b e : ℕ) : ℚ := (b-2:ℕ) * (1/2^e)
def bill (Q : Margin.Quote d) (b e g : ℕ) := ticket b e + AngleCount.bill Q g

set_option exponentiation.threshold 1024 in
theorem bound (Q : Margin.Quote d) (h₀ : 55 ≤ d) (hd : d ≤ 256) (h : (graph n os).Nodup)
    (hf : Frontier.fits G k b) (hc : fits k b e m) (hn : os.length ≤ 5517) :
    (F) os ≤ (bill Q b e os.length : ℝ) := by
  have hb := rank bits t rows os h hf hc hn
  have hh := (measureReal_mono (s₁ := Set.ofPred (Signed.interrupted bits t os))
    (s₂ := Set.ofPred (Fiber.broke bits t os))
    fun v hv hi => hv (Mirror.shifts t _ _ _ _ hi)).trans hb
  refine (Margin.general Q bits rows t h₀ hd os hh).trans ?_
  rw [bill,ticket,AngleCount.bill,Rat.cast_add,Rat.cast_add,AngleCount.real_cost]
  push_cast
  unfold AngleCount.reserve
  linarith only [show 0 ≤ (1:ℝ)/2^80 by positivity]
end Circuit.Bands
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
