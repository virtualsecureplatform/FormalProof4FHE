module
public import FormalProof4FHE.HasteBoots.HayateSwitchSpongeTagLoad

@[expose] public section
/-! Normal return of the release tagged body with an arbitrary
lane-wise permutation. The output call runs the extracted squeeze
body, whose own fuel is separate from the caller's fuel. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 135000
set_option exponentiation.threshold 1024

variable {X : Type}

open InputIndexedOracle (Byte)
open NativeRootMessage (Digest)
open Wire
open Source.Code (Entry Path Total)
namespace Sponge
variable {W : Type}

namespace Tag

variable (k : Kernel W) (x : Request) (g : Grid W) {i j : ℕ}

def ready (s : State W) : Frame W := ⟨27,[(4,packed s)],()⟩

def done (v : Vector Digest) : Frame W := ⟨88,[(0,outputCells v)],()⟩

theorem permutation (s : State W) :
    Path (vm k) p (outer g s 17) 3 (ready (k.step s)) := by
  intro b
  refine exhausted 75 76 19 17 rfl ?_
  exact ⟨rfl,rfl,rfl,trivial⟩

attribute [local irreducible] squeeze Squeeze.extract Code.evaluate

theorem output (s : State W) :
    Path (vm k) p (ready s) 1 (done (k.output s)) := by
  intro b
  let m := (ready s).before (vm k) p b 0
  have step : (vm k).run p ((ready s).start b) 1 =
      Code.resume 0 88 ((squeeze k (packed s)).map (·,m)) := rfl
  rw [squeeze_eq] at step
  rw [step]
  exact ⟨rfl,rfl,rfl,trivial⟩

theorem last (v : Vector Digest) (b : Store W) :
    (vm k).run p ((done v).start b) 1 = .returned (outputCells v) () := rfl

def result := k.output (k.step (absorbed k (rows x 8) 17))

def fuel := 3+(8*24+4+17*82+3+1+1)
def run := Code.evaluate (vm k) p fuel (args x)
def execute := (run k x).bind Squeeze.read

attribute [local irreducible] Machine.run Code.Path

theorem combined :
    Path (vm k) p (loop k x blank 0) (8*24+4+17*82+3+1) (done (result k x)) := by
  have a := Code.Path.trans (constructed k x (le_refl 8)) (startWords k _ x)
  have b := Code.Path.trans a (words k _ (le_refl 17))
  exact Code.Path.trans (Code.Path.trans b (permutation k _ _)) (output k _)

theorem run_eq : run k x = some (outputCells (result k x)) :=
  Squeeze.returned (enter k x) (combined k x) (last k _)

theorem execute_eq : execute k x = some (result k x) := by
  rw [execute,run_eq]
  exact output_eq _

end Tag

end Sponge
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
