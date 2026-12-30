module
public import FormalProof4FHE.HasteBoots.HayateSwitchSpongeKeccakStart

@[expose] public section
/-! A prefix of the 25 in-place writes. Each χ result uses the old
state. The unused tail of the model array is preserved. -/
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

namespace Keccak

def updated (s : Matrix) (c q : ℕ) : Vec := fun l =>
  round (lane s l) c (Fin.ofNat 25 q)

def installed (s : Matrix) (c : ℕ) : ℕ → V Word
  | 0 => packed s
  | n+1 => (installed s c n).replace [n] (simd (updated s c n))

def partialState (s : Matrix) (c n : ℕ) : Matrix := fun q =>
  if q < n then updated s c q else s q

theorem installed_eq (s : Matrix) (c : ℕ) {n : ℕ} (h : n ≤ 25) :
    installed s c n = packed (partialState s c n) := by
  induction n with
  | zero =>
    unfold partialState
    simp [installed]
  | succ n ih =>
    have hn : n < 25 := h
    rw [installed,ih hn.le,packed,Cell.replace,ite_eq_left hn,packed]
    congr 1
    funext q
    by_cases eq : q = n
    · subst q
      simp [partialState,Cell.replace]
    · simp [partialState,eq,show q < n+1 ↔ q < n by omega]

def nextState (s : Matrix) (c : ℕ) := partialState s c 25

theorem lane_next (s : Matrix) (c : ℕ) (l : Fin 8) :
    lane (nextState s c) l = round (lane s l) c := by
  funext q
  change partialState s c 25 q.val l = _
  have eq : Fin.ofNat 25 q.val = q := Fin.ext (Nat.mod_eq_of_lt q.isLt)
  rw [partialState,ite_eq_left q.isLt,updated,eq]

def broadcast (j : ℕ) := rc j % 2^64

theorem broadcast_eq {j : ℕ} (h : j < 24) : broadcast j = rc j :=
  Nat.mod_eq_of_lt (rc_fits ⟨j,h⟩)

end Keccak

end Sponge
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
