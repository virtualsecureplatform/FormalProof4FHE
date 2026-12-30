module
public import FormalProof4FHE.HasteBoots.HayateSwitchSpongeTagWord

@[expose] public section
/-! All eight-byte slice requests are in bounds, including the
last word at offset 128. Hence the fallible slice-to-array conversion
succeeds before the unchecked unwrap. -/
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

def sliced (g : Grid W) (s : State W) (w i : ℕ) (f : Store W) :=
  atLane g s w i f 53 [(89,.word i),(94,.vector 8 (window (g i) (w*8)))]

def decoded (g : Grid W) (s : State W) (w i : ℕ) (f : Store W) :=
  atLane g s w i f 67 [(89,.word i),(90,part (chunk (g i) (w*8)))]

theorem sliceLane (hw : w < 17) (hi : i < 8) :
    Path (vm k) p (atLane g s w i f 47 [(89,.word i),(96,.word i)]) 1
      (sliced g s w i f) := by
  intro b
  let e := atLane g s w i f 47 [(89,.word i),(96,.word i)]
  let m := e.before (vm k) p b 0
  have step : (vm k).run p (e.start b) 1 = Code.resume 94 53
      ((regionAt 136 (g i) (w*8%2^64) ((w+1)%2^64*8%2^64)).map (·,m)) := by
    dsimp only [m,e]
    interval_cases i <;> rfl
  rw [Nat.mod_eq_of_lt (by omega : w*8 < 2^64),
    Nat.mod_eq_of_lt (by omega : w+1 < 2^64),Nat.mod_eq_of_lt (by omega : (w+1)*8 < 2^64),
    region_word (by omega) (by omega)] at step
  change (sliced g s w i f).has ((vm k).run p (e.start b) 1)
  rw [step]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem readLane : Path (vm k) p (sliced g s w i f) 3 (decoded g s w i f) := by
  intro b
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem storeLane (hi : i < 8) :
    Path (vm k) p (decoded g s w i f) 2
      (inner g s w (i+1) (put f i (part (chunk (g i) (w*8))))) := by
  intro b
  refine through 71 hi rfl ?_
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,replace_vec f _ hi,rfl,trivial⟩

theorem lane (hw : w < 17) (hi : i < 8) :
    Path (vm k) p (inner g s w i (working g (w*8) i)) 9
      (inner g s w (i+1) (working g (w*8) (i+1))) := by
  rw [working_step]
  exact ((((nextLane k g s _ hi).trans (checkLane k g s _ hi)).trans
    (sliceLane k g s _ hw hi)).trans (readLane k g s _)).trans (storeLane k g s _ hi)

theorem lanes (hw : w < 17) (hi : i ≤ 8) :
    Path (vm k) p (inner g s w 0 (working g (w*8) 0)) (i*9)
      (inner g s w i (working g (w*8) i)) := by
  induction i with
  | zero => intro b; exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  | succ i ih =>
    rw [Nat.succ_mul]
    exact (ih (by omega)).trans (lane k g s hw hi)

end Tag

end Sponge
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
