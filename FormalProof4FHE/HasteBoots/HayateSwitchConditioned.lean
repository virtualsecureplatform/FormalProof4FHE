module
public import FormalProof4FHE.HasteBoots.HayateSwitchRecover
public import FormalProof4FHE.HasteBoots.HayateSwitchPQ

@[expose] public section
/-! The phase-conditioned version of the projected-opening theorem permits
hash chains that absorb only the request, even when the next verifier state
depends on the answer. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch
open Finset Module HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

namespace PublicCoin

namespace Dialogue

variable {Y : Type} [Fintype Y] {D R n : ℕ}
open Quantum HayateFiatShamir
open scoped ENNReal

variable {Z : Type} [Fintype Z] [DecidableEq Z] [DecidableEq Y] [AddCommGroup Y]
    {L : LocalSig} {W : QReg → Type} {A : QReg}
    (I : L.Interp) (adv : QuantumComp L (qromBatchSpec (Option Z) Y) W A) (ρ : SubState A)
    {p : Dialogue Y D R}


theorem Names.quantum (c : Names p Z (Σ B, W B)) (hp : Protected n p)
    (large : 1 < R) {q Q : ℕ} (hq : adv.IsTotalQueryBound q) (hQ : adv.IsPointBound Q) :
    success I adv ρ (c.event n) ≤
      ENNReal.ofReal ((n:ℝ) / R) *
        ENNReal.ofReal ((1 + 2 * Real.sqrt ((q:ℝ) * Q)) ^ 2) := by
  have pos : (1:ℝ) < R := by exact_mod_cast large
  let hit := fun (i : Fin n) (f : Option Z → Y) (m : Σ B, W B) =>
    c.test i f (c.pick i.val f m) (f (c.pick i.val f m))
  refine (covered I adv ρ _ hit (c.detected hp)).trans ?_
  have sum : (n:ℝ) / R = ∑ _ : Fin n, 1 / (R:ℝ) := by simp [nsmul_eq_mul,div_eq_mul_inv]
  rw [sum,ENNReal.ofReal_sum_of_nonneg (by intros; positivity),Finset.sum_mul]
  refine sum_le_sum fun i _ => ?_
  refine conditioned I adv ρ hq hQ (c.atLevel i.val) (c.test i) (c.pick i.val)
    (c.inside i.val) (c.causal i.val) (c.independent i) (by positivity)
    ((div_lt_one (by linarith : 0 < (R:ℝ))).mpr pos) ?_
  intro f z
  unfold rate
  rw [div_le_div_iff₀ (by positivity) (by linarith),one_mul]
  exact_mod_cast c.small_test i f z

end Dialogue

open HayateDesign HayateFiatShamir
open scoped ENNReal

set_option exponentiation.threshold 1024

variable {Z : Type} [Fintype Z] [DecidableEq Z]

theorem registered_quantum (b : Setup → Attack (Option Z))
    (names : ∀ a, (joint liveRoots a).Names Z (b a).Leaf) :
    avg (fun a => (b a).probability ((names a).event 25)) ≤
      ENNReal.ofReal (1 / (2:ℝ)^131) := by
  refine (setup_risk live_protected _ (fun _ => Attack.atMostOne _ _) ?_).trans price_budget
  intro a ok
  exact ((names a).quantum (b a).I (b a).adv (b a).ρ ok (by decide)
    (b a).total (b a).points).trans (b a).cost

end PublicCoin

end
end FormalProof4FHE.HasteBoots.HayateSwitch
