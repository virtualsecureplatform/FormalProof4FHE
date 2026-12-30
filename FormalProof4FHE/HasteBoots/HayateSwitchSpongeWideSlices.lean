module
public import FormalProof4FHE.HasteBoots.HayateSwitchSpongeWideLoops

@[expose] public section
/-! For a direct block the base offset is added to the word
offset. For a padded block the end is computed from the next
word. Both index operations produce exactly eight bytes. -/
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

def sliced (d : Block) (g : Grid W) (s : State W) (w i : ℕ) (f : Store W) :=
  during d g s w i f (d.pick 70 106) [(d.pick 41 124,.word i),
    (d.pick 46 129,.vector 8 (window (g i) (d.pos w)))]

theorem sliceDirect {n o : ℕ} (bound : o+136 ≤ n) (fits : n < 2^64)
    (hw : w < 17) (hi : i < 8) :
    let d := Block.direct n o bound fits
    Path (vm k) p (checked d g s w i f) 1 (sliced d g s w i f) := by
  intro d b
  let e := checked d g s w i f
  let m := e.before (vm k) p b 0
  have step : (vm k).run p (e.start b) 1 = Code.resume 46 70
      ((regionAt n (g i) (o+w*8) ((o+w*8+8)%2^64)).map (·,m)) := by
    dsimp only [m,e]
    interval_cases i <;> rfl
  rw [Nat.mod_eq_of_lt (by omega : o+w*8+8 < 2^64),region_word rfl (by omega)] at step
  change (sliced d g s w i f).has ((vm k).run p (e.start b) 1)
  rw [step]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem slicePadded (hw : w < 17) (hi : i < 8) :
    Path (vm k) p (checked .padded g s w i f) 1 (sliced .padded g s w i f) := by
  intro b
  let e := checked .padded g s w i f
  let m := e.before (vm k) p b 0
  have step : (vm k).run p (e.start b) 1 = Code.resume 129 106
      ((regionAt 136 (g i) (w*8%2^64) ((w+1)%2^64*8%2^64)).map (·,m)) := by
    dsimp only [m,e]
    interval_cases i <;> rfl
  rw [Nat.mod_eq_of_lt (by omega : w*8 < 2^64),
    Nat.mod_eq_of_lt (by omega : w+1 < 2^64),Nat.mod_eq_of_lt (by omega : (w+1)*8 < 2^64),
    region_word (by omega) (by omega)] at step
  change (sliced .padded g s w i f).has ((vm k).run p (e.start b) 1)
  rw [step]
  simp only [sliced,Block.pos,Block.offset,Nat.zero_add]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem sliceLane (hw : w < 17) (hi : i < 8) :
    Path (vm k) p (checked d g s w i f) 1 (sliced d g s w i f) := by
  cases d with
  | direct _ _ h fit => exact sliceDirect k g s f h fit hw hi
  | padded => exact slicePadded k g s f hw hi

end Wide

end Sponge
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
