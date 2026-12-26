module
public import FormalProof4FHE.TFHE.PBSCountdownMatch
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Countdown
open Triple.Dormant
open Merge (Key Frame)
open Response (attach)
variable (rows : RowLaws stock) (t : Twiddles) (b : Fin 1 → Bool) (d : ℕ)
variable (k : Response.Fixed) (z : Frame)
local notation "μ" => Merge.keys rows

def event (z₀ : Response.Fixed → Frame) (j : ℕ) (a : Merge.Key) :=
  let x : Response.Fixed := (a.1,a.2.1,a.2.2.2)
  Parity.disrupted (secret a.1) t a.2 (file t x (z₀ x)) (0,0) (chain j)

theorem disruption (z₀ : Response.Fixed → Frame) (j : ℕ) (hj : j ≤ 5516) :
    (μ).real (Set.ofPred (event t z₀ j)) ≤ Parity.charge j := by
  apply Gates.average _ _ (Parity.charge_nonneg _)
  intro q
  have he (R : RingTape) : (dist rows).real {p | event t z₀ j (q,R,p)} =
      𝔼 W, (rowDist rows).real {r | event t z₀ j (q,R,W,r)} :=
    Coupled.mean_left _ (fun W r => event t z₀ j (q,R,W,r))
  rw [History.law,Coupled.mean_left _ (fun R p => event t z₀ j (q,R,p))]
  simp only [he]
  have hh := Coupled.avg_flag (rowDist rows)
    (fun p : RingTape × SwitchMasks => fun r => event t z₀ j (q,p.1,p.2,r))
    (Parity.charge_nonneg j) (by
      intro r
      rw [←Finset.univ_product_univ,Finset.expect_product]
      have hp := Parity.sequence (secret q) t r (fun R => file t (q,R,r) (z₀ (q,R,r)))
        (0,0) (chain j) (by rw [←append];exact Fiber.self_linked _) (by simpa [chain] using hj)
      rw [show (chain j).length = j by simp [chain]] at hp
      exact hp)
  rw [←Finset.univ_product_univ,Finset.expect_product] at hh
  exact hh

/-- The selected frame may depend on the secret, all ring masks
and all primitive row errors, even adversarially. -/
theorem selected (hd : 42 ≤ d) (z₀ : Response.Fixed → Frame) (j : ℕ) (hj : j ≤ 5516) :
    Response.mean rows (fun a => |Response.bias t d a (z₀ a) j|) ≤ Parity.charge j := by
  refine (Response.mean_le rows (fun a => difference t d a (z₀ a) hd j)).trans ?_
  exact (Response.one rows (event t z₀ j)).le.trans (disruption rows t z₀ j hj)
end Circuit.Countdown
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
