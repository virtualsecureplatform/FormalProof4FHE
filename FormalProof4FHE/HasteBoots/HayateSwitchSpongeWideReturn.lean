module
public import FormalProof4FHE.HasteBoots.HayateSwitchSpongeWideRows

@[expose] public section
/-! Normal return after the last block, using the extracted
eight-way squeeze and the receiver state of the permutation call. -/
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

variable (k : Kernel W) (t : Tail W) (s : State W) (g : Grid W) {i : ℕ}

def ready (s : State W) : Frame W := ⟨62,[(14,packed s)],()⟩

def done (v : Vector Digest) : Frame W := ⟨121,[(0,outputCells v)],()⟩

theorem permutation :
    Path (vm k) p (outer .padded g s 17) 3 (ready (k.step s)) := by
  intro b
  refine exhausted 110 111 48 17 rfl ?_
  exact ⟨rfl,rfl,rfl,trivial⟩

attribute [local irreducible] squeeze Squeeze.extract Code.evaluate

theorem output : Path (vm k) p (ready s) 1 (done (k.output s)) := by
  intro b
  let m := (ready s).before (vm k) p b 0
  have step : (vm k).run p ((ready s).start b) 1 =
      Code.resume 0 121 ((squeeze k (packed s)).map (·,m)) := rfl
  rw [squeeze_eq] at step
  rw [step]
  exact ⟨rfl,rfl,rfl,trivial⟩

theorem last (v : Vector Digest) (b : Store W) :
    (vm k).run p ((done v).start b) 1 = .returned (outputCells v) () := rfl

def lastFuel := 3+8*12+4+17*84+3+1

attribute [local irreducible] Machine.run Code.Path
theorem endPath (safe : t.o+136 < 2^64) :
    Path (vm k) p (loop t.src t.n t.o s) lastFuel
      (done (k.output (advanceState k .padded (rows t 8) s))) := by
  have a := Code.Path.trans (prepare k t s safe) (words k _ _ _ (le_refl 17))
  exact Code.Path.trans (Code.Path.trans a (permutation k _ _)) (output k _)

end Wide

end Sponge
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
