module
public import FormalProof4FHE.HasteBoots.HayateSwitchSpongeWideReturn
public import FormalProof4FHE.HasteBoots.HayateSwitchSpongeWideDigest

@[expose] public section
/-! The exact number of loop iterations is the number of remaining
whole blocks. The last block is mandatory, including for empty
messages. The slice bound prevents wrapping in the final while test. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

variable {X : Type}

open InputIndexedOracle (Byte)
open NativeRootMessage (Digest)
open Wire
open Source.Code (Entry Path Total)
namespace Sponge
variable {W : Type}

namespace Wide

variable (k : Kernel W) (s : State W) (xs : Vector Bytes) {n o : ℕ}

def cost (b : ℕ) := b*blockFuel + lastFuel

theorem cost_succ (b : ℕ) : cost (b+1) = blockFuel + cost b := by
  rw [cost,cost,Nat.succ_mul]
  ac_rfl

attribute [local irreducible] Machine.run Code.Path Code.evaluate

theorem path (size : ∀ i, (xs i).length = n) (safe : n+136 < 2^64) (h : o ≤ n) :
    Path (vm k) p (loop (entries xs) n o s) (cost ((n-o)/136)) (done (target k s xs o)) := by
  generalize hc : (n-o)/136 = b
  induction b generalizing o s with
  | zero =>
    let t : Tail W := ⟨entries xs,n,o,h,by omega⟩
    have result := endPath k t s (by dsimp only [t]; omega)
    rw [suffix_eq k s xs t rfl size] at result
    exact result
  | succ b ih =>
    have full : o+136 ≤ n := by omega
    have fit : n < 2^64 := by omega
    rw [cost_succ,← direct_eq k s xs size full fit]
    exact Code.Path.trans (direct k _ s full fit) (ih _ full (by omega))

theorem target_zero : target k (initial k) xs 0 = fun i => k.hash (xs i) := by
  funext i
  rw [target,List.drop_zero]
  rfl

theorem allBlocks (size : ∀ i, (xs i).length = n) (safe : n+136 < 2^64) :
    Path (vm k) p (loop (entries xs) n 0 (initial k)) (cost (n/136))
      (done (fun i => k.hash (xs i))) := by
  have result := path k (initial k) xs size safe (Nat.zero_le _)
  rw [Nat.sub_zero,target_zero] at result
  exact result

end Wide

end Sponge
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
