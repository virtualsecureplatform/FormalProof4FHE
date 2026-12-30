module
public import FormalProof4FHE.HasteBoots.HayateSwitchSpongeWideBytes

@[expose] public section
/-! Padding the later lanes leaves earlier rows unchanged.
Every row is zero up to the iteration that fills it, so no stale
bytes can enter the last absorption. -/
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

variable (k : Kernel W) (t : Tail W) (s : State W) (g : Grid W) {i : ℕ}

def rows (t : Tail W) : ℕ → Grid W
  | 0 => blank
  | i+1 => fill t (rows t i) i

theorem clean {j : ℕ} (h : i ≤ j) : rows t i j = blank j := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [rows,fill_other _ _ (by omega)]
    exact ih (by omega)

theorem good {j : ℕ} (hi : i < j) {xs : Bytes} (n : xs.length = t.len)
    (v : Fits (rest t i) xs) : Fits (rows t j i) (pad xs) := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [rows]
    by_cases h : i = j
    · subst j
      exact fill_fits t _ (clean t le_rfl) n v
    · rw [fill_other t _ h]
      exact ih (by omega)

theorem paddedWord (i : Fin 8) {xs : Bytes} (n : xs.length = t.len)
    (v : Fits (rest t i.val) xs) (w : ℕ) (hw : w < 17) :
    chunk (rows t 8 i.val) (Block.padded.pos w) = pageWord (pad xs) w := by
  funext b
  simp only [Block.pos,Block.offset,Nat.zero_add]
  exact good t i.isLt n v (w*8+b.val) (by rw [pad_length (n.trans_lt t.bound)]; omega)

theorem allRows (hi : i ≤ 8) :
    Path (vm k) p (padding t s blank 0) (i*12) (padding t s (rows t i) i) := by
  induction i with
  | zero => intro b; exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  | succ i ih =>
    rw [Nat.succ_mul,rows]
    exact (ih (by omega)).trans (writeRow k t s _ hi)

theorem toWords : Path (vm k) p (padding t s g 8) 4 (outer .padded g s 0) := by
  intro b
  refine exhausted 78 79 27 8 rfl ?_
  exact ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem prepare (safe : t.o+136 < 2^64) :
    Path (vm k) p (loop t.src t.n t.o s) (3+8*12+4) (outer .padded (rows t 8) s 0) :=
  ((stopLoop k t s safe).trans (allRows k t s (le_refl 8))).trans (toWords k t s _)

end Wide

end Sponge
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
