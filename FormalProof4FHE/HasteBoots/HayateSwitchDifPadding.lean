module
public import FormalProof4FHE.HasteBoots.HayateSwitchDifTiles

@[expose] public section
/-! The bound on the nonzero prefix is preserved by a complete
pass. The first two passes are sparse for inverse rate at least four,
so the dense tiled closure is unreachable on these inputs. -/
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

namespace Parallel


theorem zeros_next {h c a : ℕ} {v : Row} (w : F)
    (pad : Zeros a (h+h) c v) :
    Zeros (min a h) h (c*2) (done (h+h) (layer h w) v c) := by
  intro b hb i active lt
  have bi : b/2 < c := by omega
  have left : a ≤ i := by omega
  have zeroL := pad (b/2) bi i left (by omega)
  have zeroR := pad (b/2) bi (h+i) (by omega) (by omega)
  have eval := completed (n := h+h) (layer h w) v bi
  rcases Nat.mod_two_eq_zero_or_one b with e|e
  · have loc : b*h = b/2*(h+h) := by
      calc
        _ = (b/2*2)*h := by rw [show b/2*2 = b by omega]
        _ = _ := by rw [mul_assoc,two_mul]
    rw [loc,eval i (by omega),layer_l _ _ lt,zeroL,zeroR,add_zero]
  · have loc : b*h = b/2*(h+h)+h := by
      calc
        _ = (b/2*2+1)*h := by rw [show b/2*2+1 = b by omega]
        _ = _ := by rw [Nat.succ_mul,mul_assoc,two_mul]
    rw [loc,← drop_drop]
    change dropAt _ _ (h+i) = _
    rw [eval _ (by omega),layer_r,zeroL,zeroR,sub_zero,zero_mul]

structure Limits (r d c a : ℕ) : Prop where
  depth : r + 6 ≤ d
  bound : d ≤ 20
  chunks : c = 1 ∨ c = 2 ∨ 4 ≤ c
  split : c = 1 → 0 < r
  rate : 4*a ≤ c*2^d
  room : c*2^d < 2^64

namespace Limits

variable {r c a : ℕ}

theorem positive (h : Limits r d c a) : 0 < c := by
  have p := h.chunks
  omega

theorem tiled (h : Limits (r+1) (d+1) c a) (few : c < 4) :
    c ≤ 2 ∧ a ≤ 2^d := by
  have p := h.chunks
  have le : c ≤ 2 := by omega
  have size := h.rate.trans (Nat.mul_le_mul_right _ le)
  rw [pow_succ] at size
  exact ⟨le,by omega⟩

theorem smaller (h : Limits (r+1) (d+1) c a) :
    Limits r d (c*2) (min a (2^d)) := by
  have e : c*2*2^d = c*2^(d+1) := by rw [mul_assoc,← pow_succ']
  have p := h.chunks
  exact ⟨by have := h.depth; omega, by have := h.bound; omega,
    by omega, by omega, e.symm ▸ (Nat.mul_le_mul_left 4 (min_le_left _ _)).trans h.rate,
    e.trans_lt h.room⟩

end Limits

end Parallel

end Dif

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
