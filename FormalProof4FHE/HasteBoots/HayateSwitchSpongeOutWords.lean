module
public import FormalProof4FHE.HasteBoots.HayateSwitchSpongeOutTranspose

@[expose] public section
/-! The first pass produces eight rows of eight little-endian words.
The second pass starts with a zeroed array of digest-sized byte rows. -/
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

variable (k : Kernel W) (s : State W) {w : ℕ}

theorem pane_end (w : ℕ) : pane k s w 8 = pane k s (w+1) 0 := by
  funext a b
  rw [pane,pane]
  congr 1
  exact propext (by omega)

theorem wordLoop (hw : w ≤ 8) :
    Path (vm k) p (inFrame s 0 blank) (w*58) (inFrame s w (pane k s w 0)) := by
  induction w with
  | zero =>
    rw [pane_start]
    intro b
    exact ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩
  | succ w ih =>
    rw [Nat.succ_mul,← pane_end]
    exact (ih (by omega)).trans (((openWord k s _ hw).trans (lanes k s hw (le_refl 8))).trans
      (exitWord k s _ w))

def words (k : Kernel W) (s : State W) := pane k s 8 0

theorem lookup {i : ℕ} (hi : i < 8) (hw : w < 8) :
    words k s i w = part (k.store (s w ⟨i,hi⟩)) := by
  rw [words,pane,ite_eq_left (Or.inl ⟨hw,hi⟩),temporary,dite_eq_left hi]

def output (k : Kernel W) (s : State W) (i : ℕ) (g : Grid W) : Frame W :=
  ⟨13,[(2,grid 8 8 (words k s)),(36,grid 8 64 g),(40,counter i 8)],()⟩

theorem prepare : Path (vm k) p (inFrame s 8 (words k s)) 4 (output k s 0 blank) := by
  intro b
  refine exhausted 6 7 5 8 rfl ?_
  exact ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩

def activeRow (k : Kernel W) (s : State W) (i w : ℕ) (g : Grid W) : Live (Data W) :=
  [(2,grid 8 8 (words k s)),(36,grid 8 64 g),(40,counter (i+1) 8),
    (45,.word i),(48,counter w 8)]

def innerRow (k : Kernel W) (s : State W) (i w : ℕ) (g : Grid W) : Frame W :=
  ⟨27,activeRow k s i w g,()⟩

variable (g : Grid W) {i : ℕ}

theorem openRow (hi : i < 8) : Path (vm k) p (output k s i g) 4 (innerRow k s i 0 g) := by
  intro b
  refine more 40 41 17 hi rfl ?_
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

def selected (k : Kernel W) (s : State W) (i w : ℕ) (g : Grid W) : Frame W :=
  ⟨35,(49,.present (.word w)) :: activeRow k s i (w+1) g,()⟩

theorem choose (i : ℕ) (hw : w < 8) :
    Path (vm k) p (innerRow k s i w g) 2 (selected k s i w g) := by
  intro b
  refine more 48 49 31 hw rfl ?_
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem closeRow (i : ℕ) :
    Path (vm k) p (innerRow k s i 8 g) 3 (output k s (i+1) g) := by
  intro b
  refine exhausted 48 49 31 8 rfl ?_
  exact ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩

end Squeeze

end Sponge
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
