module
public import FormalProof4FHE.HasteBoots.HayateSwitchSpongeWideLanes

@[expose] public section
/-! The unaligned load reads the complete temporary array. Both
paths check the state index before fetching the old word for XOR. -/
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

def vectorFrame (d : Block) (g : Grid W) (s : State W) (w pc : ℕ) (data : Live (Data W)) :
    Frame W :=
  ⟨pc,(d.pick 28 115,.word w) :: (data ++ d.locals g s (w+1)),()⟩

def loaded (k : Kernel W) (d : Block) (g : Grid W) (s : State W) (w : ℕ) :=
  vectorFrame d g s w (d.pick 68 104) [(d.pick 56 141,simd (gathered k g (d.pos w)))]

def fetched (k : Kernel W) (d : Block) (g : Grid W) (s : State W) (w : ℕ) :=
  vectorFrame d g s w (d.pick 76 108)
    [(d.pick 56 141,simd (gathered k g (d.pos w))),(d.pick 63 148,.word w)]

def mixed (k : Kernel W) (d : Block) (g : Grid W) (s : State W) (w : ℕ) :=
  vectorFrame d g s w (d.pick 84 112)
    [(d.pick 61 146,simd (mix k (s w) (gathered k g (d.pos w))))]

theorem gather :
    Path (vm k) p (inner d g s w 8 (working g (d.pos w) 8)) 4 (loaded k d g s w) := by
  unfold loaded
  rw [← load_end]
  intro b
  cases d
  · refine exhausted 36 37 46 8 rfl ?_
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  · refine exhausted 119 120 80 8 rfl ?_
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem fetch (hw : w < 17) :
    Path (vm k) p (loaded k d g s w) 1 (fetched k d g s w) := by
  intro b
  cases d
  · refine through 76 (by omega : w < 25) rfl ?_
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  · refine through 108 (by omega : w < 25) rfl ?_
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem combine (hw : w < 17) :
    Path (vm k) p (fetched k d g s w) 1 (mixed k d g s w) := by
  intro b
  let e := fetched k d g s w
  let m := e.before (vm k) p b 0
  have step : (vm k).run p (e.start b) 1 = Code.resume (d.pick 61 146) (d.pick 84 112)
      (common k 743 [if w < 25 then simd (s w) else .empty,simd (gathered k g (d.pos w))] m) := by
    dsimp only [m,e]
    cases d <;> rfl
  rw [ite_eq_left (by omega : w < 25)] at step
  change (mixed k d g s w).has ((vm k).run p (e.start b) 1)
  rw [step]
  dsimp only [m,e]
  cases d
  · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem store (hw : w < 17) :
    Path (vm k) p (mixed k d g s w) 2
      (outer d g (writeWord s w (mix k (s w) (gathered k g (d.pos w)))) (w+1)) := by
  intro b
  cases d
  · refine through 92 (by omega : w < 25) rfl ?_
    exact ⟨rfl,rfl,rfl,rfl,rfl,replace_packed s _ (by omega),rfl,trivial⟩
  · refine through 116 (by omega : w < 25) rfl ?_
    exact ⟨rfl,rfl,rfl,replace_packed s _ (by omega),rfl,trivial⟩

end Wide

end Sponge
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
