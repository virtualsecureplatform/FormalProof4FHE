module
public import FormalProof4FHE.HasteBoots.HayateSwitchCommitSplit

@[expose] public section
/-! Rejoin both release paths after the mutable write. The next level
uses the old input end as its base and decrements the current width in bits. -/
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

def written (d k : ℕ) (f : Store) (wide : Bool) : Frame :=
  ⟨if wide then 11 else 12,[(1,Code.borrow p),(2,.word d),(3,label),(5,.word (k+1)),
    (17,.word (Layout.base d k)),(slot,.vector (slots d) f)],()⟩

variable {w : Writer} {d k n : ℕ} {f : Store} {H : Hash} {c : ℕ → Column n}

def call (w : Writer) (f : Store) (d k : ℕ) (wide : Bool) (m : Locals Data Unit) :=
  Code.resume (if wide then 34 else 39) (if wide then 11 else 12)
    (update w (level d k) wide (slice f (Layout.base d (k+1)) (2^(k+1)))
      slot (Layout.base d k) (2^k) m)

theorem invoked (d k : ℕ) (w : Writer) (f b : Store) (wide : Bool) :
    (vm w).run p ((branch d k f wide).start b) 1 =
      call w f d k wide ((branch d k f wide).before (vm w) p b 0) := by
  cases wide <;> rfl

theorem stored (spec : Correct w H) (ok : Layout.Holds H c d (k+1) f)
    (le : k+1 ≤ d) (hi : d < 32) (wide : Bool) (sel : wide = decide (2^k ≥ 8)) :
    Path (vm w) p (branch d k f wide) 1 (written d k (extend H c d k f) wide) := by
  intro b
  let m := (branch d k f wide).before (vm w) p b 0
  have live : m.slots slot = .vector (slots d) f := by
    unfold m
    cases wide <;> rfl
  have step := update_eq w f spec ok le hi m live
  rw [← sel] at step
  rw [invoked,call,step]
  unfold m
  cases wide <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem back (w : Writer) (d k : ℕ) (f : Store) (wide : Bool) (bound : k < 31) :
    Path (vm w) p (written d k f wide) 2 (head d k f) := by
  have size : sub (k+1) 1 = k := by rw [sub_eq (by omega) (by omega),Nat.add_sub_cancel]
  intro b
  cases wide <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,congrArg Cell.word size,rfl,trivial⟩

theorem pass (spec : Correct w H) (ok : Layout.Holds H c d (k+1) f)
    (le : k+1 ≤ d) (hi : d < 32) :
    Path (vm w) p (head d (k+1) f) 7 (head d k (extend H c d k f)) := by
  have start := ((index w f le hi).trans (divided w f le)).trans (dispatch w f d k)
  exact (start.trans (stored spec ok le hi _ rfl)).trans (back _ _ _ _ _ (by omega))

theorem loop (spec : Correct w H) (ok : Layout.Holds H c d k f)
    (le : k ≤ d) (hi : d < 32) :
    ∃ g, Path (vm w) p (head d k f) (7*k) (head d 0 g) ∧ Layout.Holds H c d 0 g := by
  induction k generalizing f with
  | zero =>
    exact ⟨f,by intro b; exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩,ok⟩
  | succ k ih =>
    obtain ⟨g,walk,layout⟩ := ih (extended H c le ok) (by omega)
    rw [Nat.mul_succ,add_comm (7*k) 7]
    exact ⟨g,(pass spec ok le hi).trans walk,layout⟩

end Walk

end Commit
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
