module
public import FormalProof4FHE.HasteBoots.HayateSwitchDifSegments

@[expose] public section
/-! Parallel writes to disjoint windows. Each job reads its own
input slice and supplies the local output. A final ragged tile may
have any positive length up to the tile width. -/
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


abbrev Jobs := ℕ → Option Row

def width (n w b : ℕ) := min w (n-b*w)

def assembled (w : ℕ) (jobs : Jobs) : Row :=
  fun i => ((jobs (i/w)).getD (fun _ => 0)) (i%w)

def Present (n w : ℕ) (jobs : Jobs) := ∀ b, b*w < n → (jobs b).isSome

def scatter (v : Row) (start n w : ℕ) (jobs : Jobs) : Option Row :=
  if 0 < w ∧ Present n w jobs then some (writeAt v start n (assembled w jobs)) else none

theorem write_congr {u z : Row} (h : Same n u z) (v : Row) (start : ℕ) :
    writeAt v start n u = writeAt v start n z := by
  funext i
  unfold writeAt
  split
  · exact h _ (by omega)
  rfl

theorem tile_index {i w : ℕ} (pos : 0 < w) (hi : i < n) :
    i/w*w < n ∧ i%w < width n w (i/w) ∧ i/w*w + i%w = i := by
  have e := Nat.div_add_mod i w
  rw [mul_comm w] at e
  exact ⟨by omega,lt_min (Nat.mod_lt _ pos) (by omega),e⟩

theorem scatter_eq (v z : Row) (start n w : ℕ) (jobs : Jobs) (pos : 0 < w)
    (each : ∀ b, b*w < n → ∃ u, jobs b = some u ∧ Same (width n w b) u (dropAt z (b*w))) :
    scatter v start n w jobs = some (writeAt v start n z) := by
  have live : Present n w jobs := by
    intro b h
    obtain ⟨u,e,_⟩ := each b h
    rw [e]
    rfl
  rw [scatter,ite_eq_left ⟨pos,live⟩]
  apply congrArg some
  apply write_congr
  intro i hi
  obtain ⟨hb,hr,ei⟩ := tile_index pos hi
  obtain ⟨u,e,he⟩ := each (i/w) hb
  rw [assembled,e,Option.getD_some,he _ hr,dropAt,ei]

theorem scatter_chunks (v : Row) (c w : ℕ) (op : Row → Row) (jobs : Jobs) (pos : 0 < w)
    (each : ∀ b < c, ∃ u, jobs b = some u ∧ Same w u (op (dropAt v (b*w)))) :
    scatter v 0 (c*w) w jobs = some (done w op v c) := by
  rw [done,← show writeAt v 0 (c*w) (blocks w op v) =
      patch (c*w) v (blocks w op v) by funext i; simp [writeAt,patch]]
  apply scatter_eq _ _ _ _ _ _ pos
  intro b lt
  have hb : b < c := Nat.lt_of_mul_lt_mul_right lt
  obtain ⟨u,e,h⟩ := each b hb
  refine ⟨u,e,?_⟩
  intro i hi
  have small := hi.trans_le (min_le_left w (c*w-b*w))
  rw [dropAt,block_at _ _ _ _ small]
  exact h _ small

end Parallel

end Dif

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
