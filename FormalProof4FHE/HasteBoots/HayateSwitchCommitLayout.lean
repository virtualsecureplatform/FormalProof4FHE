module
public import FormalProof4FHE.HasteBoots.HayateSwitchCommitInit

@[expose] public section
/-! In the Rust flat array the leaves come first. With h bits still to
reduce, the current level begins at 2^(d+1) − 2^(h+1). The invariant
covers every finished level, including the unmodified leaves. -/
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
open Wire.Replay.Honest (root input)
open Source.Code (Entry Path Total)
namespace Commit

namespace Layout
open WhirMultiProof (node)

def base (d h : ℕ) := 2^(d+1) - 2^(h+1)
def level (d k : ℕ) := d-(k+1)+1

variable {d h k : ℕ}

theorem start (d : ℕ) : base d d = 0 := Nat.sub_self _
theorem finish (d : ℕ) : base d 0 = slots d-1 := by unfold base slots; omega

theorem nonempty (d : ℕ) : 0 < slots d := by
  have : 1 < 2^(d+1) := Nat.one_lt_pow (by omega) (by decide)
  unfold slots
  omega

theorem room (d : ℕ) : 2^d ≤ slots d := by
  have : 0 < 2^d := Nat.pow_pos (by decide)
  rw [slots,pow_succ]
  omega

theorem fits (bound : d < 32) : slots d < 2^64 := by
  have : 2^(d+1) < 2^64 := Nat.pow_lt_pow_right (by decide) (by omega)
  unfold slots
  omega

theorem next (le : k+1 ≤ d) : base d (k+1) + 2^(k+1) = base d k := by
  have : 2^(k+1+1) ≤ 2^(d+1) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_succ _ (k+1)] at this
  unfold base
  rw [pow_succ _ (k+1)]
  omega

theorem within (le : h ≤ d) : base d h + 2^h ≤ slots d := by
  have := Nat.pow_le_pow_right (show 0 < 2 by decide) (Nat.succ_le_succ le)
  have pos : 0 < 2^h := Nat.pow_pos (by decide)
  unfold base slots
  rw [pow_succ _ h]
  rw [pow_succ _ h] at this
  omega

theorem earlier (lo : k < h) (le : h ≤ d) : base d h + 2^h ≤ base d k := by
  have a : 2^(k+1) ≤ 2^h := Nat.pow_le_pow_right (by decide) lo
  have b : 2^(h+1) ≤ 2^(d+1) := Nat.pow_le_pow_right (by decide) (by omega)
  unfold base
  rw [pow_succ _ h]
  rw [pow_succ _ h] at b
  omega

variable {width : ℕ} (H : Hash) (c : ℕ → Column width)

def hashes (l : ℕ) (i : ℕ) := H (input H c l i)
def Holds (d h : ℕ) (f : Store) :=
  ∀ b, h ≤ b → b ≤ d → ∀ i, i < 2^b →
    f (base d b + i) = digest (hashes H c (d-b) i)

def parents (H : Hash) (l : ℕ) (xs : ℕ → Digest) (i : ℕ) :=
  H (node l i (xs (2*i),xs (2*i+1)))

def extend (d k : ℕ) (f : Store) := copy f (base d k) (2^k)
  (crop (2^k) (digest ∘ hashes H c (level d k)))

theorem parents_eq (d k : ℕ) :
    parents H (level d k) (hashes H c (d-(k+1))) = hashes H c (level d k) := rfl

theorem prepared (d : ℕ) (f : Store) (z : V)
    (leaves : ∀ i, i < 2^d → f i = digest (H (leaf i (c i)))) :
    Holds H c d d (initial (2^d) f z) := by
  intro b lo hi i lt
  obtain rfl := Nat.le_antisymm hi lo
  rw [start,zero_add,initial_eq f z lt,leaves _ lt,Nat.sub_self]
  rfl

theorem extended {f : Store} (le : k+1 ≤ d) (ok : Holds H c d (k+1) f) :
    Holds H c d k (extend H c d k f) := by
  intro h lo hi i lt
  unfold extend
  rcases eq_or_lt_of_le lo with rfl|early
  · rw [copy_inside _ _ lt,crop_eq _ lt,show d-k = level d k by unfold level; omega]
    rfl
  rw [copy_before _ _ _ ((Nat.add_lt_add_left lt _).trans_le (earlier early hi))]
  exact ok h early hi i lt

theorem result {f : Store} (ok : Holds H c d 0 f) :
    f (slots d-1) = digest (root H c d) := by
  have eq := ok 0 le_rfl (by omega) 0 (by decide)
  rw [finish,Nat.add_zero,Nat.sub_zero] at eq
  exact eq

end Layout

end Commit
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
