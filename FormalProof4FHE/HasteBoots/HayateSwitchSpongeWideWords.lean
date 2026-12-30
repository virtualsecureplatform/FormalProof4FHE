module
public import FormalProof4FHE.HasteBoots.HayateSwitchSpongeWideVector

@[expose] public section
/-! The first w words have received their XOR and the remaining
words agree with the entering state. This invariant applies to the
full-block and padded-block loops, including all capacity words. -/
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

variable (k : Kernel W) (d : Block) (g : Grid W) (s : State W)
    {w i : ℕ} (f : Store W)

def accumulated (k : Kernel W) (d : Block) (g : Grid W) (s : State W) (w : ℕ) :
    State W := fun q =>
  if q < w then mix k (s q) (gathered k g (d.pos q)) else s q

theorem untouched : accumulated k d g s 0 = s := by
  funext q
  simp [accumulated]

theorem nextWord (w : ℕ) :
    accumulated k d g s (w+1) = writeWord (accumulated k d g s w) w
      (mix k (accumulated k d g s w w) (gathered k g (d.pos w))) := by
  funext q
  by_cases h : q = w
  · subst q
    simp [accumulated,writeWord]
  · simp [accumulated,writeWord,h,show q < w+1 ↔ q < w by omega]

theorem word (hw : w < 17) :
    Path (vm k) p (outer d g (accumulated k d g s w) w) 84
      (outer d g (accumulated k d g s (w+1)) (w+1)) := by
  rw [nextWord]
  have a := (startLanes k d g (accumulated k d g s w) hw).trans (lanes k d g _ hw (le_refl 8))
  have b := (a.trans (gather k d g _)).trans (fetch k d g _ hw)
  exact (b.trans (combine k d g _ hw)).trans (store k d g _ hw)

theorem words (hw : w ≤ 17) :
    Path (vm k) p (outer d g s 0) (w*84) (outer d g (accumulated k d g s w) w) := by
  induction w with
  | zero =>
    rw [untouched]
    intro b
    cases d
    · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
    · exact ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩
  | succ w ih =>
    rw [Nat.succ_mul]
    exact (ih (by omega)).trans (word k d g s hw)

def advanceState (k : Kernel W) (d : Block) (g : Grid W) (s : State W) :=
  k.step (accumulated k d g s 17)

theorem lane_eq (i : Fin 8) (xs : Bytes)
    (bytes : ∀ w, w < 17 → chunk (g i.val) (d.pos w) = pageWord xs w) :
    lane (advanceState k d g s) i = k.absorb (lane s i) xs := by
  rw [advanceState,step_lane,Kernel.absorb]
  apply congrArg k.permute
  funext w
  rw [lane,accumulated]
  by_cases h : w.val < 17
  · rw [ite_eq_left h,ite_eq_left h,mix,gathered,bytes _ h]
    rfl
  · rw [ite_eq_right h,ite_eq_right h]
    rfl

end Wide

end Sponge
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
