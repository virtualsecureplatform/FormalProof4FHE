module
public import FormalProof4FHE.HasteBoots.HayateSwitchSpongeWideWords

@[expose] public section
/-! The while test is on the end of the next block. In particular
the equality case absorbs the complete block before padding.
One iteration executes the 17 word loops, permutes and advances
the offset by exactly 136 bytes. -/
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

variable (k : Kernel W) (g : Grid W) (s : State W) {n o : ℕ}

theorem test (safe : o+136 < 2^64) (b : Store W) :
    let e := loop g n o s
    (vm k).run p (e.start b) 1 =
      .atBlock (if o+136 ≤ n then 16 else 17) (e.before (vm k) p b 0) := by
  intro e
  have raw : (vm k).run p (e.start b) 1 =
      .atBlock (if decide ((o+136)%2^64 ≤ n) then 16 else 17) (e.before (vm k) p b 0) := rfl
  simp only [raw,Nat.mod_eq_of_lt safe,decide_eq_true_eq]

theorem continueLoop (h : o+136 ≤ n) (fit : n < 2^64) :
    Path (vm k) p (loop g n o s) 3 (outer (.direct n o h fit) g s 0) := by
  intro b
  rw [show 3 = 1+2 from rfl,Machine.run_add,test k g s (by omega),ite_eq_left h]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem continueState (h : o+136 ≤ n) (fit : n < 2^64) :
    Path (vm k) p (outer (.direct n o h fit) g s 17) 4 (loop g n (o+136) (k.step s)) := by
  intro b
  refine exhausted 23 24 25 17 rfl ?_
  refine ⟨rfl,rfl,rfl,rfl,rfl,?_,trivial⟩
  exact congrArg Cell.word (Nat.mod_eq_of_lt (by omega : o+136 < 2^64))

def blockFuel := 3+17*84+4

attribute [local irreducible] Machine.run Code.Path
theorem direct (h : o+136 ≤ n) (fit : n < 2^64) :
    Path (vm k) p (loop g n o s) blockFuel
      (loop g n (o+136) (advanceState k (.direct n o h fit) g s)) :=
  Code.Path.trans (Code.Path.trans (continueLoop k g s h fit)
    (words k _ _ _ (le_refl 17))) (continueState k g _ h fit)

end Wide

end Sponge
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
