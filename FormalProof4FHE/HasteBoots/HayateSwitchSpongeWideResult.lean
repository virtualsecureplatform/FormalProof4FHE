module
public import FormalProof4FHE.HasteBoots.HayateSwitchSpongeWidePath

@[expose] public section
/-! Generic SHAKE adapter with eight real slice lengths in the
arguments. The caller establishes that the lengths agree, and the
initial length read controls the fuel. For concrete words the
statement uses bytewise XOR and a supplied lane permutation. -/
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

variable (k : Kernel W) (s : State W) (xs : Vector Bytes) {n o : ℕ}

def args (xs : Vector Bytes) : List (V W) :=
  [.vector 8 fun j => input (xs (Fin.ofNat 8 j))]

theorem args_eq (size : ∀ i, (xs i).length = n) :
    args (W := W) xs = [grid 8 n (entries xs)] := by
  simp only [args,grid,entries,input,size]

def fuel (n : ℕ) := 5+(cost (n/136)+1)
def run := Code.evaluate (vm k) p (fuel (xs 0).length) (args xs)
def execute := (run k xs).bind Squeeze.read

attribute [local irreducible] Machine.run Code.Path Code.evaluate

theorem run_eq (size : ∀ i, (xs i).length = n) (safe : n+136 < 2^64) :
    run k xs = some (outputCells (fun i => k.hash (xs i))) := by
  rw [run,args_eq xs size,size]
  exact Squeeze.returned (enter k _ _) (allBlocks k xs size safe) (last k _)

theorem execute_eq (size : ∀ i, (xs i).length = n) (safe : n+136 < 2^64) :
    execute k xs = some (fun i => k.hash (xs i)) := by
  rw [execute,run_eq k xs size safe]
  exact output_eq (W := W) (fun i => k.hash (xs i))

theorem concrete_eq (perm : Lane Chunk → Lane Chunk) (size : ∀ i, (xs i).length = n)
    (safe : n+136 < 2^64) :
    execute (concrete perm) xs = some (fun i => (concrete perm).hash (xs i)) :=
  execute_eq _ xs size safe

end Wide

end Sponge
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
