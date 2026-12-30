module
public import FormalProof4FHE.HasteBoots.HayateSwitchAverage

@[expose] public section
/-! Quantum extraction bound for a role and statement selected by the prover,
including the exceptional setup probability. Full prefixes need no decoding
assumption. For compressed inputs the bound is on the linked event. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch
open Finset Module HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

namespace PublicCoin

open Plan
set_option maxRecDepth 11000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 1024

open NativeFields HayateDesign

variable {g : Fin 6 → Goldilocks} {a : Setup} {i : Fin 6}
open HayateFiatShamir Quantum
open scoped ENNReal

def price : ℝ := (25 / (2:ℝ)^266) * (1 + 2 * 2^64)^2

theorem price_nonneg : 0 ≤ price := by unfold price; positivity

theorem price_budget :
    ENNReal.ofReal (6 / (2:ℝ)^268) + ENNReal.ofReal price ≤
      ENNReal.ofReal (1 / (2:ℝ)^131) := by
  rw [← ENNReal.ofReal_add (by positivity) price_nonneg]
  apply ENNReal.ofReal_le_ofReal
  norm_num [price]

variable {Z : Type} [Fintype Z] [DecidableEq Z]

theorem Attack.cost (b : Attack Z) :
    ENNReal.ofReal (((25 : ℕ) : ℝ) / ((2^266 : ℕ) : ℝ)) *
      ENNReal.ofReal ((1 + 2 * Real.sqrt ((b.q : ℝ) * b.Q)) ^ 2) ≤
      ENNReal.ofReal price := by
  have limit : Real.sqrt ((b.q : ℝ) * b.Q) ≤ (2:ℝ)^64 := by
    rw [Real.sqrt_le_iff,sq]
    exact ⟨by positivity,mul_le_mul (by exact_mod_cast b.qt) (by exact_mod_cast b.pt)
      (by positivity) (by positivity)⟩
  push_cast
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  unfold price
  gcongr
  norm_num


theorem Attack.fixed (b : Attack Z) (route : (joint g a).Routing Z b.Leaf)
    (ok : Dialogue.Protected 25 (joint g a)) :
    b.probability (route.event 25) ≤ ENNReal.ofReal price := by
  exact (route.quantum b.I b.adv b.ρ ok (by decide) b.total b.points).trans b.cost

theorem linked_quantum (b : Setup → Attack Z)
    (route : ∀ a, (joint liveRoots a).Routing Z (b a).Leaf) :
    avg (fun a => (b a).probability ((route a).event 25)) ≤
      ENNReal.ofReal (1 / (2:ℝ)^131) :=
  (setup_risk live_protected _ (fun _ => Attack.atMostOne _ _)
    (fun a ha => (b a).fixed (route a) ha)).trans price_budget

abbrev Prefix (a : Setup) := Option (joint liveRoots a).Addr

def game (a : Setup) (b : Attack (Prefix a)) (play : b.Leaf → (joint liveRoots a).Play) :=
  b.probability (fun f leaf => (joint liveRoots a).win (play leaf) fun t => f (some t))

theorem quantum (b : ∀ a : Setup, Attack (Prefix a))
    (play : ∀ a, (b a).Leaf → (joint liveRoots a).Play) :
    avg (fun a => game a (b a) (play a)) ≤ ENNReal.ofReal (1 / (2:ℝ)^131) := by
  refine (setup_risk live_protected _ (fun _ => Attack.atMostOne _ _) ?_).trans price_budget
  intro a ok
  have h := (b a).fixed ((joint liveRoots a).full (play a)) ok
  have eq : ((joint liveRoots a).full (play a)).event 25 =
      (fun f leaf => (joint liveRoots a).win (play a leaf) fun t => f (some t)) :=
    funext fun _ => funext fun _ => propext (Dialogue.full_event _ _ _)
  rw [eq] at h
  exact h

end PublicCoin

end
end FormalProof4FHE.HasteBoots.HayateSwitch
