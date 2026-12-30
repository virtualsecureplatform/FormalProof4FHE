module
public import FormalProof4FHE.HasteBoots.HayateSwitchSpongeTagBody
public import FormalProof4FHE.HasteBoots.HayateSwitchSpongeGather

@[expose] public section
/-! The two remaining range iterators select a word and a lane.
The temporary array starts with eight zero u64 values. -/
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

def outer (g : Grid W) (s : State W) (w : ℕ) : Frame W :=
  ⟨15,[(4,packed s),(6,grid 8 136 g),(75,counter w 17)],()⟩

def active (g : Grid W) (s : State W) (w i : ℕ) (f : Store W) : Live (Data W) :=
  [(4,packed s),(6,grid 8 136 g),(75,counter (w+1) 17),(80,.word w),
    (81,.vector 8 f),(84,counter i 8)]

def inner (g : Grid W) (s : State W) (w i : ℕ) (f : Store W) : Frame W :=
  ⟨33,active g s w i f,()⟩

def atLane (g : Grid W) (s : State W) (w i : ℕ) (f : Store W) (pc : ℕ)
    (extra : Live (Data W)) : Frame W :=
  ⟨pc,extra ++ active g s w (i+1) f,()⟩

theorem startWords (x : Request) : Path (vm k) p (loop k x g 8) 4 (outer g (zero k) 0) := by
  intro b
  refine exhausted 10 11 7 8 rfl ?_
  exact ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem startLanes (hw : w < 17) :
    Path (vm k) p (outer g s w) 4 (inner g s w 0 (working g (w*8) 0)) := by
  rw [working_start]
  intro b
  refine more 75 76 19 hw rfl ?_
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem nextLane (hi : i < 8) :
    Path (vm k) p (inner g s w i f) 2
      (atLane g s w i f 41 [(85,.present (.word i))]) := by
  intro b
  refine more 84 85 37 hi rfl ?_
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem checkLane (hi : i < 8) :
    Path (vm k) p (atLane g s w i f 41 [(85,.present (.word i))]) 1
      (atLane g s w i f 47 [(89,.word i),(96,.word i)]) := by
  intro b
  refine through 47 hi rfl ?_
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

end Tag

end Sponge
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
