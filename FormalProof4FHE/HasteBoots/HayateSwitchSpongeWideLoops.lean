module
public import FormalProof4FHE.HasteBoots.HayateSwitchSpongeWideVM

@[expose] public section
/-! The full and final block loops have distinct program counters
and locals. Each executes four blocks to allocate a temporary array
and start the lane iterator for one of the 17 words. -/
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

def Block.pick {α : Type} (d : Block) (a b : α) : α :=
  match d with
  | .direct .. => a
  | .padded => b

def active (d : Block) (g : Grid W) (s : State W) (w i : ℕ)
    (f : Store W) : Live (Data W) :=
  d.pick [(28,.word w),(29,.word (d.pos w)),(33,.vector 8 f),(36,counter i 8)]
    [(115,.word w),(116,.vector 8 f),(119,counter i 8)] ++ d.locals g s (w+1)

def inner (d : Block) (g : Grid W) (s : State W) (w i : ℕ) (f : Store W) : Frame W :=
  ⟨d.pick 41 72,active d g s w i f,()⟩

def during (d : Block) (g : Grid W) (s : State W) (w i : ℕ) (f : Store W)
    (pc : ℕ) (extra : Live (Data W)) : Frame W :=
  ⟨pc,extra ++ active d g s w (i+1) f,()⟩

theorem startLanes (hw : w < 17) :
    Path (vm k) p (outer d g s w) 4 (inner d g s w 0 (working g (d.pos w) 0)) := by
  rw [working_start]
  intro b
  cases d with
  | direct n o bound fits =>
    refine more 23 24 25 hw rfl ?_
    refine ⟨rfl,rfl,rfl,?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
    exact congrArg Cell.word (show (o+w*8%2^64)%2^64 = o+w*8 by omega)
  | padded =>
    refine more 110 111 48 hw rfl ?_
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

def chosen (d : Block) (g : Grid W) (s : State W) (w i : ℕ) (f : Store W) :=
  during d g s w i f (d.pick 52 88) [(d.pick 37 120,.present (.word i))]

theorem nextLane (hi : i < 8) :
    Path (vm k) p (inner d g s w i f) 2 (chosen d g s w i f) := by
  intro b
  cases d
  · refine more 36 37 46 hi rfl ?_
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  · refine more 119 120 80 hi rfl ?_
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

def checked (d : Block) (g : Grid W) (s : State W) (w i : ℕ) (f : Store W) :=
  during d g s w i f (d.pick 60 98) [(d.pick 41 124,.word i),(d.pick 48 131,.word i)]

theorem checkLane (hi : i < 8) :
    Path (vm k) p (chosen d g s w i f) 1 (checked d g s w i f) := by
  intro b
  cases d
  · refine through 60 hi rfl ?_
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  · refine through 98 hi rfl ?_
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

end Wide

end Sponge
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
