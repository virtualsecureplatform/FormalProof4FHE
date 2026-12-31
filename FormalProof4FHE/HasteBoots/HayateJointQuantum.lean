module
public import FormalProof4FHE.HasteBoots.HayateJointProgram

@[expose] public section
/-! Quantum bound for the joint projected opening. Full transcript addresses
work without a decoder hypothesis. With shorter addresses, only replays
linked to a fixed decoder are charged here. No hash assumption is hidden
in the full-address experiment. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open HayateDesign PublicCoin HayateFiatShamir Quantum MeasureTheory
open scoped ENNReal
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option exponentiation.threshold 1024

variable {Y Z : Type} [Fintype Y] [DecidableEq Y] [AddCommGroup Y]
  [Fintype Z] [DecidableEq Z] {bound : ℕ} [NeZero bound]

structure Adversary (Z Y : Type) [Fintype Z] [DecidableEq Z] [Fintype Y]
    [DecidableEq Y] [AddCommGroup Y] where
  L : LocalSig
  W : QReg → Type
  A : QReg
  I : L.Interp
  adv : QuantumComp L (qromBatchSpec Z Y) W A
  ρ : SubState A
  q : ℕ
  Q : ℕ
  total : adv.IsTotalQueryBound q
  points : adv.IsPointBound Q
  qt : q ≤ 2^64
  pt : Q ≤ 2^64

abbrev Adversary.Leaf (b : Adversary Z Y) := Σ B, b.W B

def Adversary.probability (b : Adversary Z Y) (event : (Z → Y) → b.Leaf → Prop) :=
  HayateFiatShamir.success b.I b.adv b.ρ event

theorem Adversary.total_mass (b : Adversary Z Y) (event : (Z → Y) → b.Leaf → Prop) :
    b.probability event ≤ 1 := avg_le fun _ => measure_le_one _ _

theorem Adversary.cost (b : Adversary Z Y) :
    ENNReal.ofReal (((23 : ℕ) : ℝ) / ((2^266 : ℕ) : ℝ)) *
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
  gcongr <;> norm_num

variable (f : ∀ a : Setup, Family Y a bound)

theorem fixed {a : Setup} (b : Adversary Z Y)
    (r : (program (f a)).Routing Z b.Leaf)
    (ok : Dialogue.Protected 23 (program (f a))) :
    b.probability (r.event 23) ≤ ENNReal.ofReal price :=
  (r.quantum b.I b.adv b.ρ ok (by decide) b.total b.points).trans b.cost

theorem linked_quantum (b : Setup → Adversary Z Y)
    (r : ∀ a, (program (f a)).Routing Z (b a).Leaf) :
    avg (fun a => (b a).probability ((r a).event 23)) ≤
      ENNReal.ofReal (1 / (2:ℝ)^131) :=
  (setup_risk (random_setup f) _ (fun _ => Adversary.total_mass _ _)
    (fun a ha => fixed f (b a) (r a) ha)).trans price_budget

abbrev Address (a : Setup) := Option (program (f a)).Addr

def game (a : Setup) (b : Adversary (Address f a) Y)
    (play : b.Leaf → (program (f a)).Play) :=
  b.probability fun table leaf => (program (f a)).win (play leaf) fun t => table (some t)

theorem quantum (b : ∀ a : Setup, Adversary (Address f a) Y)
    (play : ∀ a, (b a).Leaf → (program (f a)).Play) :
    avg (fun a => game f a (b a) (play a)) ≤ ENNReal.ofReal (1 / (2:ℝ)^131) := by
  refine (setup_risk (random_setup f) _ (fun _ => Adversary.total_mass _ _) ?_).trans price_budget
  intro a ok
  have h := fixed f (b a) ((program (f a)).full (play a)) ok
  have eq : ((program (f a)).full (play a)).event 23 =
      (fun table leaf => (program (f a)).win (play a leaf) fun t => table (some t)) :=
    funext fun _ => funext fun _ => propext (Dialogue.full_event _ _ _)
  rw [eq] at h
  exact h

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
