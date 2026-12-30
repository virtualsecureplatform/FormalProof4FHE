module
public import FormalProof4FHE.HasteBoots.HayateSwitchSpongeOutMachine

@[expose] public section
/-! Transpose the first eight SIMD words. For each stored word, the
inner loop writes all eight scalar lanes. Its invariant records the
cut through the current word, leaving later array elements unchanged. -/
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

variable (k : Kernel W) (s : State W) {w i : ℕ} (g : Grid W)

def moving (k : Kernel W) (s : State W) (w i : ℕ) (g : Grid W) : Frame W :=
  ⟨33,(24,.present (.word i)) :: core k s w (i+1) g,()⟩

theorem lane (hi : i < 8) :
    Path (vm k) p (inner k s w i g) 2 (moving k s w i g) := by
  intro b
  refine more 23 24 29 hi rfl ?_
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem write (hw : w < 8) (hi : i < 8) :
    Path (vm k) p (moving k s w i g) 4
      (inner k s w (i+1) (place g i w (temporary k (s w) i))) := by
  intro b
  refine through 37 hi rfl ?_
  refine through 41 hi rfl ?_
  refine through 45 hw rfl ?_
  refine ⟨rfl,rfl,rfl,?_,rfl,rfl,rfl,rfl,trivial⟩
  change (grid 8 8 g).replace [i,w] (if i < 8 then temporary k (s w) i else .empty) = _
  rw [ite_eq_left hi,replace_grid g _ hi hw]

def pane (k : Kernel W) (s : State W) (w i : ℕ) : Grid W := fun lane word =>
  if word < w ∧ lane < 8 ∨ word = w ∧ lane < i then temporary k (s word) lane else .word 0

theorem pane_start : pane k s 0 0 = blank := by
  funext a b
  simp [pane,blank]

theorem pane_step (w i : ℕ) :
    pane k s w (i+1) = place (pane k s w i) i w (temporary k (s w) i) := by
  funext a b
  unfold place put pane
  by_cases ai : a = i <;> by_cases bw : b = w
  · subst a b
    simp
  · subst a
    simp [bw]
  · subst b
    simp [ai,show a < i+1 ↔ a < i by omega]
  · simp [ai,bw]

theorem lanes (hw : w < 8) (hi : i ≤ 8) :
    Path (vm k) p (inner k s w 0 (pane k s w 0)) (i*6)
      (inner k s w i (pane k s w i)) := by
  induction i with
  | zero => intro b; exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  | succ i ih =>
    rw [Nat.succ_mul,pane_step]
    exact ((ih (by omega)).trans (lane k s _ hi)).trans (write k s _ hw hi)

theorem exitWord (w : ℕ) :
    Path (vm k) p (inner k s w 8 g) 3 (inFrame s (w+1) g) := by
  intro b
  refine exhausted 23 24 29 8 rfl ?_
  exact ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩

end Squeeze

end Sponge
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
