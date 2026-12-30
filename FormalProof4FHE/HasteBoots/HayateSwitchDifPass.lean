module
public import FormalProof4FHE.HasteBoots.HayateSwitchDifSegments

@[expose] public section
/-! Composition of in-place DIF passes. After visiting all the
chunks, the next pass sees twice as many consecutive half-sized
subproblems, with the squared generator. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

open HayateDesign NativeFields
open HayateGoldSix (K)
open HayateAffineFold HayateOrbit
open Finset

namespace Dif
variable {a : Setup} {j k : Fin 6} {d n : ℕ}
open ConcreteNTTBitReverse (word)
open HayateKeyTransform (low highPart dif evaluation)
open WhirBooleanRows (join)
open Buffers

variable {v u z : Row} {w : F} {c : ℕ}


theorem in_half {h i : ℕ} (hi : i < 2^h) : 2^h+i < 2^(h+1) := by
  rw [pow_succ]
  omega

theorem Same.dif (same : Same (2^d) v u) (w : F) :
    Same (2^d) (HayateKeyTransform.dif d w v) (HayateKeyTransform.dif d w u) := by
  induction d generalizing v u w with
  | zero => exact same
  | succ d ih =>
    have l : Same (2^d) (HayateKeyTransform.low d v) (HayateKeyTransform.low d u) := by
      intro i hi
      rw [HayateKeyTransform.low,HayateKeyTransform.low,same i (hi.trans_le (Nat.pow_le_pow_right (by decide) (by omega))),
        same _ (in_half hi)]
    have r : Same (2^d) (highPart d w v) (highPart d w u) := by
      intro i hi
      rw [highPart,highPart,same i (hi.trans_le (Nat.pow_le_pow_right (by decide) (by omega))),
        same _ (in_half hi)]
    intro i hi
    rw [HayateKeyTransform.dif,HayateKeyTransform.dif]
    by_cases h : i < 2^d
    · rw [WhirBooleanRows.left h,WhirBooleanRows.left h]
      exact ih l _ _ h
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
    rw [WhirBooleanRows.right,WhirBooleanRows.right]
    rw [pow_succ] at hi
    exact ih r _ j (by omega)

def Complete (d c : ℕ) (w : F) (v z : Row) :=
  ∀ b < c, Same (2^d) (dropAt z (b*2^d)) (dif d w (dropAt v (b*2^d)))

def Pass (d c : ℕ) (w : F) (v u : Row) :=
  ∀ b < c, Same (2^(d+1)) (dropAt u (b*2^(d+1))) (layer (2^d) w (dropAt v (b*2^(d+1))))

theorem pass_done (d c : ℕ) (w : F) (v : Row) :
    Pass d c w v (done (2^d+2^d) (layer (2^d) w) v c) := by
  intro b hb
  rw [pow_succ,Nat.mul_two]
  exact completed _ _ hb

theorem Complete.peel (next : Complete d (c*2) (w^2) u z) (step : Pass d c w v u) :
    Complete (d+1) c w v z := by
  intro b hb i hi
  have l := next (b*2) (by omega)
  have r := next (b*2+1) (by omega)
  have hstep := step b hb
  have double : b*2*2^d = b*2^(d+1) := by rw [mul_assoc,← pow_succ']
  rw [double] at l
  rw [Nat.succ_mul,double] at r
  let start := b*2^(d+1)
  have lo : Same (2^d) (dropAt u start) (HayateKeyTransform.low d (dropAt v start)) := by
    intro j hj
    rw [hstep j (hj.trans_le (Nat.pow_le_pow_right (by decide) (by omega))),layer_l _ _ hj]
    rfl
  have high : Same (2^d) (dropAt u (start+2^d)) (highPart d w (dropAt v start)) := by
    intro j hj
    rw [← drop_drop]
    change dropAt u start (2^d+j) = _
    rw [hstep _ (in_half hj),layer_r]
    rfl
  rw [dif]
  by_cases lt : i < 2^d
  · rw [WhirBooleanRows.left lt]
    exact (l.trans (lo.dif _)) i lt
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt lt)
  rw [WhirBooleanRows.right]
  rw [pow_succ] at hi
  have p := (r.trans (high.dif _)) j (by omega)
  rw [← drop_drop] at p
  exact p

theorem Complete.one (h : Complete d 1 w v z) :
    Same (2^d) z (dif d w v) := by
  have z₀ (x : Row) : dropAt x 0 = x := by funext j; simp [dropAt]
  simpa [z₀] using h 0 (by decide)

theorem Complete.zero (c : ℕ) (w : F) (v : Row) : Complete 0 c w v v := by
  intro b _ i _
  rfl

end Dif

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
