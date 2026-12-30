module
public import FormalProof4FHE.HasteBoots.HayateSwitchSpongeOutWrite

@[expose] public section
/-! A byte at offset u is taken from state word u / 8 at byte u % 8.
This is the invariant of the second nested loop. It also pins the
unwritten bytes and the other seven lanes of every slice copy. -/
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

namespace Squeeze

variable (k : Kernel W) (s : State W) (g : Grid W) {i w : ℕ}

def octets (x : Chunk) : Store W :=
  fun j => if h : j < 8 then octet (x ⟨j,h⟩) else .empty

theorem copied (hi : i < 8) (hw : w < 8) (x : Chunk) :
    Path (vm k) p (writing k s i w g (bytes 8 x)) 2
      (innerRow k s i (w+1) (patch g i (w*8) 8 (octets x))) := by
  intro b
  let m := (writing k s i w g (bytes 8 x)).before (vm k) p b 0
  have step : (vm k).run p ((writing k s i w g (bytes 8 x)).start b) 1 =
      Code.resume 54 53 ((copy (grid 8 64 g) i (w*8) 8 (.vector 8 (octets x))).map
        fun v => (.empty,m.write 36 v)) := rfl
  rw [copy_eq g _ hi (by omega)] at step
  rw [show 2 = 1+1 from rfl,Machine.run_add,step]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

def result (k : Kernel W) (s : State W) (i w : ℕ) : Grid W := fun r u =>
  if h : r < 8 ∧ u < 64 ∧ (r < i ∨ r = i ∧ u < w*8) then
    octet (k.output s ⟨r,h.1⟩ ⟨u,h.2.1⟩)
  else .word 0

theorem result_start : result k s 0 0 = blank := by
  funext a b
  simp [result,blank]

theorem result_step (hi : i < 8) (hw : w < 8) :
    patch (result k s i w) i (w*8) 8 (octets (encoded k s ⟨i,hi⟩ w)) =
      result k s i (w+1) := by
  funext r u
  rw [patch]
  split
  · obtain ⟨rfl,low,up⟩ := ‹_ ∧ _ ∧ _›
    rw [octets,dite_eq_left (by omega),result,dite_eq_left (by omega),Kernel.output]
    simp only [encoded,show u/8 = w by omega,show u-w*8 = u%8 by omega]
  · unfold result
    split <;> split <;> first | rfl | omega

theorem result_end (i : ℕ) : result k s i 8 = result k s (i+1) 0 := by
  funext r u
  unfold result
  split <;> split <;> first | rfl | omega

theorem emit (hi : i < 8) (hw : w < 8) :
    Path (vm k) p (innerRow k s i w (result k s i w)) 9
      (innerRow k s i (w+1) (result k s i (w+1))) := by
  rw [← result_step k s hi hw]
  let a := (choose k s (result k s i w) i hw).trans (checked k s _ w hi)
  let b := (ranged k s (result k s i w) hi hw).trans (bounds k s _ hi hw)
  exact (((a.trans b).trans (converted k s _ hi hw)).trans (copied k s _ hi hw _))

theorem row (hi : i < 8) (hw : w ≤ 8) :
    Path (vm k) p (innerRow k s i 0 (result k s i 0)) (w*9)
      (innerRow k s i w (result k s i w)) := by
  induction w with
  | zero => intro b; exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  | succ w ih =>
    rw [Nat.succ_mul]
    exact (ih (by omega)).trans (emit k s hi hw)

end Squeeze

end Sponge
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
