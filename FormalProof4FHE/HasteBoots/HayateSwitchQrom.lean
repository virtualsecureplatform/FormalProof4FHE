module
public import FormalProof4FHE.HasteBoots.HayateSwitchRouting
public import FormalProof4FHE.HasteBoots.HayateReplay

@[expose] public section
/-! Quantum soundness of public-coin dialogues with bounded local loss. The
statement uses actual output probabilities and allows the output to encode
an arbitrary adaptive strategy. Compressed names are covered on paths on
which the fixed decoder recovers the right prefixes. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch
open Finset Module HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

namespace PublicCoin

namespace Dialogue

variable {Y : Type} [Fintype Y] {D R n : ℕ}
set_option exponentiation.threshold 1024

open Quantum HayateFiatShamir
open scoped ENNReal

variable {Z : Type} [Fintype Z] [DecidableEq Z] [DecidableEq Y] [AddCommGroup Y]
    {L : LocalSig} {W : QReg → Type} {A : QReg}
    (I : L.Interp) (adv : QuantumComp L (qromBatchSpec Z Y) W A) (ρ : SubState A)
    {p : Dialogue Y D R}


theorem Routing.quantum (c : Routing p Z (Σ B, W B)) (h : Protected n p)
    (large : 1 < R) {q Q : ℕ} (hq : adv.IsTotalQueryBound q) (hQ : adv.IsPointBound Q) :
    success I adv ρ (c.event n) ≤
      ENNReal.ofReal ((n : ℝ) / R) *
        ENNReal.ofReal ((1 + 2 * Real.sqrt ((q : ℝ) * Q)) ^ 2) := by
  have pos : (1 : ℝ) < R := by exact_mod_cast large
  refine (find_any I adv ρ hq hQ c.test c.guess c.causal_guess (c.event n)
    (c.detected h) (fun _ : Fin n => 1 / (R : ℝ)) (fun _ => by positivity)
    (fun _ => (div_lt_one (by linarith : 0 < (R : ℝ))).mpr pos) ?_).trans_eq ?_
  · intro i z
    unfold rate
    rw [div_le_div_iff₀ (by positivity) (by linarith),one_mul]
    exact_mod_cast c.small_test i z
  · simp [nsmul_eq_mul,div_eq_mul_inv]

theorem Routing.pq (c : Routing p Z (Σ B, W B)) (h : Protected n p)
    (steps : n ≤ 32) (rateBound : 2^266 ≤ R) {q Q : ℕ}
    (hq : adv.IsTotalQueryBound q) (hQ : adv.IsPointBound Q)
    (qt : q ≤ 2^64) (points : Q ≤ 2^64) :
    success I adv ρ (c.event n) ≤ ENNReal.ofReal (1 / (2 : ℝ)^130) := by
  have large : 1 < R := lt_of_lt_of_le (by decide) rateBound
  refine (c.quantum I adv ρ h large hq hQ).trans (HayateReplay.scaled qt points 130 ?_)
  have a : (n : ℝ) ≤ 32 := by exact_mod_cast steps
  have b : (2 : ℝ)^266 ≤ R := by exact_mod_cast rateBound
  refine le_trans (b := 32 / (2:ℝ)^266) ?_ (by norm_num)
  gcongr

theorem full_pq (play : (Σ B, W B) → p.Play) (h : Protected n p)
    (steps : n ≤ 32) (rateBound : 2^266 ≤ R)
    (adversary : QuantumComp L (qromBatchSpec (Option p.Addr) Y) W A) {q Q : ℕ}
    (hq : adversary.IsTotalQueryBound q) (hQ : adversary.IsPointBound Q)
    (qt : q ≤ 2^64) (points : Q ≤ 2^64) :
    success I adversary ρ (fun f m => p.win (play m) fun t => f (some t)) ≤
      ENNReal.ofReal (1 / (2 : ℝ)^130) := by
  simpa only [show (p.full play).event n =
      (fun f m => p.win (play m) fun t => f (some t)) from
    funext fun _ => funext fun _ => propext (full_event _ _ _)] using
      (p.full play).pq I adversary ρ h steps rateBound hq hQ qt points

end Dialogue

end PublicCoin

end
end FormalProof4FHE.HasteBoots.HayateSwitch
