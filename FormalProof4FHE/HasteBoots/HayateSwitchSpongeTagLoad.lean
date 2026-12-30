module
public import FormalProof4FHE.HasteBoots.HayateSwitchSpongeTagRead

@[expose] public section
/-! The load following the lane loop reads exactly those eight
words. Each of the 17 stores changes one position of the rate.
The eight capacity positions retain their initial value. -/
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

namespace Tag

variable (k : Kernel W) (g : Grid W) (s : State W) {w i : ℕ} (f : Store W)

def loaded (g : Grid W) (s : State W) (w : ℕ) : Frame W :=
  ⟨51,[(4,packed s),(6,grid 8 136 g),(75,counter (w+1) 17),
    (80,.word w),(106,simd (gathered k g (w*8)))],()⟩

theorem gather :
    Path (vm k) p (inner g s w 8 (working g (w*8) 8)) 4 (loaded k g s w) := by
  unfold loaded
  rw [← load_end]
  intro b
  refine exhausted 84 85 37 8 rfl ?_
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem store (hw : w < 17) :
    Path (vm k) p (loaded k g s w) 2 (outer g (writeWord s w (gathered k g (w*8))) (w+1)) := by
  intro b
  refine through 57 (by omega : w < 25) rfl ?_
  exact ⟨rfl,rfl,replace_packed s _ (by omega),rfl,rfl,trivial⟩

def absorbed (k : Kernel W) (g : Grid W) (w : ℕ) : State W :=
  fun q => if q < w then gathered k g (q*8) else fun _ => k.zero

theorem absorbed_start : absorbed k g 0 = zero k := by
  funext q
  simp [absorbed]
  rfl

theorem absorbed_step (w : ℕ) :
    absorbed k g (w+1) = writeWord (absorbed k g w) w (gathered k g (w*8)) := by
  funext q
  by_cases h : q = w
  · subst q
    simp [absorbed,writeWord]
  · simp [absorbed,writeWord,h,show q < w+1 ↔ q < w by omega]

theorem word (hw : w < 17) :
    Path (vm k) p (outer g (absorbed k g w) w) 82 (outer g (absorbed k g (w+1)) (w+1)) := by
  rw [absorbed_step]
  exact (((startLanes k g _ hw).trans (lanes k g _ hw (le_refl 8))).trans
    (gather k g _)).trans (store k g _ hw)

theorem words (hw : w ≤ 17) :
    Path (vm k) p (outer g (zero k) 0) (w*82) (outer g (absorbed k g w) w) := by
  induction w with
  | zero =>
    rw [absorbed_start]
    intro b
    exact ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩
  | succ w ih =>
    rw [Nat.succ_mul]
    exact (ih (by omega)).trans (word k g hw)

end Tag

end Sponge
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
