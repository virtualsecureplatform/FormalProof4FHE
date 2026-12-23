module
public import FormalProof4FHE.TFHE.PBSBalancedTotal
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Balanced
open Double Triple.Dormant Fiber Exposure Expansion Expansion.Term
variable {n : ℕ} (bits : Fin (n+1) → Bool) (w : Twiddles) (d : ℕ)
variable (os : List Op) (o : Op)
local notation "T" => expr n (o::os) 0

variable (rows : RowLaws stock)
variable {p q k K g m e b r : ℕ}
local notation "P" => stockLaw rows (n+1)
local notation "F" => fun ps => Set.ofPred (Tilt.failure bits w d ps)
local notation "U" => Cone.distinct n os

def fits (g k K e m b r : ℕ) : Bool :=
  DoubleView.fits k e m && decide (1 ≤ k ∧ k ≤ K ∧ b+4*e ≤ 2472 ∧ g+1 ≤ 2*K ∧
    g+2 ≤ k+b ∧ 2*g < (r+1)*(r+1) ∧ K+r ≤ b ∧ g ≤ 5517)

variable (t : Term n)
local notation "G" => List.toFinset (Chronology.graph n (Expansion.code t))
local notation "S" => Relabel.image (Relabel.order G n) G

theorem rank (ht : normalized t) (hc : fits g k K e m b r) (hn : (nodes t).length ≤ g) :
    (P).real (Set.ofPred (Fiber.broke bits w (Expansion.code t))) ≤
      K*(1/2^e) + Leaf.balance g := by
  rw [fits,Bool.and_eq_true] at hc
  obtain ⟨hk,hw,hb,he,hs,hr,hj,hg⟩ := of_decide_eq_true hc.2
  have hp := Expansion.capacity t
  have hx := Expansion.small t
  have hu := rearrange t (k := k) (b := b) (r := r) (by omega : (front t).card ≤ K)
    (by omega) (by omega) hj
  have hl := show (S).card ≤ g from Finset.card_image_le.trans ((size t).trans (by omega))
  have hh : 0 ≤ Leaf.balance g := Parity.charge_nonneg _
  refine Relabel.rank (Relabel.order G n) w bits rows _ (Expansion.nodup t ht) (by positivity) ?_
  intro ρ _ _ v h
  exact (total S hk hw hc.1 hb (Relabel.sorted _ _) hu (hl.trans hg) v h).trans (last hl)
end Circuit.Balanced
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
