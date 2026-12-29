module
public import FormalProof4FHE.HasteBoots.HayateTwoOracles

@[expose] public section
/-!
# Database projections in the two-oracle circuit

Every decision computed from a fixed probe commutes exactly
with the private operations and the challenge query. The hash
query incurs the drift proved for the compressed oracle. The
collision bound is taken once at the terminal measurement.
-/
namespace FormalProof4FHE.HasteBoots.HayateMeasurement

open NativeRootMessage (Digest)
open InputIndexedOracle (Input)
open HayateSide (Visible Memory Space bound positive)
open HayateTwoOracles (Program)
open HayateDatabase (Probe)
open HayateWave (amp mass cut)
open HayateFinding (probability)
open Quantum
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 22000
set_option exponentiation.threshold 1024

variable {D Y X B A : Type} [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B]
    [DecidableEq D] {n q : ℕ} (enc : X ↪ Input) (a : Program D Y X B)

theorem compatible_large (p : Probe A n) (test : Option A → Prop)
    (hq : q ≤ 2 * (2^64+2^40)) (hn : n ≤ 2^40+5) (j : ℕ) :
    ((a.joint q).gate j).Compatible (fun z => test (p.label enc z.2)) bound := by
  refine HayateChallenge.Box.compatible (a.gate j) (a.side q j)
    (p := fun d => test (p.label enc d)) ?_
  unfold Program.side
  refine HayateLayer.Map.surround _ _ _ positive ?_ ?_ ?_
  · exact HayateChallenge.preserves
      (HayateChallenge.linear (a.after j).matrix (a.after j).small) (fun d => test (p.label enc d))
  · exact HayateSide.drift_large enc p test hq hn
  exact HayateChallenge.preserves
    (HayateChallenge.linear (a.before j).matrix (a.before j).small) (fun d => test (p.label enc d))

theorem compatible (p : Probe A n) (test : Option A → Prop)
    (hq : q ≤ 2 * (2^64+2^40)) (hn : n ≤ 2^40) (j : ℕ) :
    ((a.joint q).gate j).Compatible (fun z => test (p.label enc z.2)) bound :=
  compatible_large enc a p test hq (by omega) j

def constant : Probe Unit 0 where
  read _ := ()
  watch _ := ∅
  bound _ := by simp
  stable _ _ _ _ _ := rfl

def collision (z : Space X B) := ¬ z.2.CollisionFree

omit [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B] in
theorem detects : (fun z : Space X B => constant.label enc z.2 = none) = collision := by
  funext z
  simp [constant,Probe.label,collision]

variable (hq : q ≤ 2 * (2^64+2^40))

include hq enc in
theorem bad_step (j : ℕ) : ((a.joint q).gate j).Compatible collision bound := by
  rw [← detects enc]
  exact compatible enc a constant (fun v => v = none) hq (by decide) _

include hq enc in
theorem bad (f : D → Y) (j : ℕ) :
    amp (cut collision ((a.joint q).run f j)) ≤ j * bound := by
  induction j with
  | zero =>
    have h : cut collision ((a.joint q).run f 0) = 0 := by
      funext z
      change (if collision z then HayatePurification.wrap (fun _ => a.init) z else 0) = 0
      by_cases hz : z.2 = Database.empty
      · simp [collision,hz,Database.collisionFree_empty]
      simp [HayatePurification.empty,hz]
    rw [h,HayateWave.zero,Nat.cast_zero,zero_mul]
  | succ j ih =>
    let c := a.joint q
    let v := c.run f j
    obtain ⟨same,drift⟩ := bad_step enc a hq j
    have inc := ((c.gate j).ask f).same (same f) v
    have hv := (((c.gate j).ask f).small v).trans (c.size f j)
    refine (drift _).trans ?_
    rw [Nat.cast_succ,add_mul,one_mul]
    exact add_le_add (inc.trans ih) (mul_le_of_le_one_right positive hv)

include hq enc in
theorem collisions [Fintype D] [Fintype Y] [Nonempty Y] :
    probability (a.joint q) q (fun _ => collision) ≤ 1/2^310 := by
  refine HayateAverage.le fun f => ?_
  have h := pow_le_pow_left₀ (HayateWave.pos _) (bad enc a hq f q) 2
  rw [HayateWave.square] at h
  have le : (q : ℝ) ≤ 2 * (2^64+2^40) := by exact_mod_cast hq
  refine h.trans ((pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) positive)
    (mul_le_mul_of_nonneg_right le positive) 2).trans ?_)
  unfold bound
  norm_num

end
end FormalProof4FHE.HasteBoots.HayateMeasurement
