module
public import FormalProof4FHE.HasteBoots.HayateSwitchCommitIndices

@[expose] public section
/-! Split the indexed range and dispatch according to its output length.
The slice passed to the writer includes exactly the current level. -/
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

namespace Walk
open Layout

variable {k d : ℕ} (w : Writer) (f : Store)

def splitFrame (d k : ℕ) (f : Store) : Frame :=
  ⟨8,[(1,Code.borrow p),(2,.word d),(3,label),(5,.word (k+1)),(8,.word (level d k)),
      (15,.word (2^k)),(17,.word (Layout.base d k)),(22,pair d k f),
      (slot,.vector (slots d) f)],()⟩

def branch (d k : ℕ) (f : Store) (wide : Bool) : Frame :=
  ⟨if wide then 9 else 10,
    [(1,Code.borrow p),(2,.word d),(3,label),(5,.word (k+1)),(8,.word (level d k)),
      (17,.word (Layout.base d k)),(20,slice f (Layout.base d (k+1)) (2^(k+1))),
      (21,.custom (.slice slot (Layout.base d k) (2^k))),(slot,.vector (slots d) f)],()⟩

theorem divided (le : k+1 ≤ d) :
    Path (vm w) p (indexed d k f) 1 (splitFrame d k f) := by
  intro b
  let m := (indexed d k f).before (vm w) p b 0
  change (splitFrame d k f).has (Code.resume 22 8
    ((splitAt slot (.vector (slots d) f) (Layout.base d (k+1)) (2^(k+1)+2^k) (2^(k+1))).map (·,m)))
  rw [split_eq le]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem dispatch (d k : ℕ) : Path (vm w) p (splitFrame d k f) 1
    (branch d k f (decide (2^k ≥ 8))) := by
  intro b
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

variable {H : Hash} {n : ℕ} {c : ℕ → Column n}

theorem asInput (ok : Layout.Holds H c d (k+1) f) (le : k+1 ≤ d) :
    slice f (Layout.base d (k+1)) (2^(k+1)) =
      array (2^(k+1)) (digest ∘ hashes H c (d-(k+1))) :=
  array_congr (ok _ le_rfl le)

theorem update_eq (spec : Correct w H) (ok : Layout.Holds H c d (k+1) f) (le : k+1 ≤ d)
    (hi : d < 32) (m : Locals Data Unit) (ht : m.slots slot = .vector (slots d) f) :
    update w (level d k) (decide (2^k ≥ 8))
        (slice f (Layout.base d (k+1)) (2^(k+1))) slot (Layout.base d k) (2^k) m =
      some (.empty,m.write slot (.vector (slots d) (extend H c d k f))) := by
  have cap := within (show k ≤ d by omega)
  have hl : level d k < 256 := by unfold level; omega
  rw [asInput _ ok le]
  simp only [update,ht,ite_eq_left cap]
  rw [show slice f (Layout.base d k) (2^k) = .vector (2^k)
    (crop (2^k) (fun i => f (Layout.base d k + i))) from rfl,spec _ _ hl (by omega),parents_eq]
  change storeSlice m slot (Layout.base d k) (2^k)
    (array (2^k) (digest ∘ hashes H c (level d k))) = _
  simp only [storeSlice,ht,array,and_true,ite_eq_left cap]
  rfl

end Walk

end Commit
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
