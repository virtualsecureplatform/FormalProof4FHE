module
public import FormalProof4FHE.HasteBoots.HayateSwitchSpongeWideSlices

@[expose] public section
/-! The unchecked unwrap consumes a successful array conversion
in both loops. Each temporary array cell receives one little-endian
word of the selected input row, with no cross-lane reads. -/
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

def decoded (d : Block) (g : Grid W) (s : State W) (w i : ℕ) (f : Store W) :=
  during d g s w i f (d.pick 94 118) [(d.pick 41 124,.word i),
    (d.pick 42 125,part (chunk (g i) (d.pos w)))]

theorem readLane : Path (vm k) p (sliced d g s w i f) 3 (decoded d g s w i f) := by
  intro b
  cases d
  · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem storeLane (hi : i < 8) :
    Path (vm k) p (decoded d g s w i f) 2
      (inner d g s w (i+1) (put f i (part (chunk (g i) (d.pos w))))) := by
  intro b
  cases d
  · refine through 102 hi rfl ?_
    exact ⟨rfl,rfl,rfl,rfl,replace_vec f _ hi,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  · refine through 120 hi rfl ?_
    exact ⟨rfl,rfl,rfl,replace_vec f _ hi,rfl,rfl,rfl,rfl,trivial⟩

theorem laneStep (hw : w < 17) (hi : i < 8) :
    Path (vm k) p (inner d g s w i (working g (d.pos w) i)) 9
      (inner d g s w (i+1) (working g (d.pos w) (i+1))) := by
  rw [working_step]
  exact ((((nextLane k d g s _ hi).trans (checkLane k d g s _ hi)).trans
    (sliceLane k d g s _ hw hi)).trans (readLane k d g s _)).trans (storeLane k d g s _ hi)

theorem lanes (hw : w < 17) (hi : i ≤ 8) :
    Path (vm k) p (inner d g s w 0 (working g (d.pos w) 0)) (i*9)
      (inner d g s w i (working g (d.pos w) i)) := by
  induction i with
  | zero =>
    intro b
    cases d
    · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
    · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  | succ i ih =>
    rw [Nat.succ_mul]
    exact (ih (by omega)).trans (laneStep k d g s hw hi)

end Wide

end Sponge
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
