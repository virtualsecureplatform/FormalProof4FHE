module
public import FormalProof4FHE.HasteBoots.HayateSwitchCommitScalar
public import FormalProof4FHE.HasteBoots.HayateSwitchCodeCommitLayers

@[expose] public section
/-! The three array constructors inside the wide node callback. Each
closure is run once per index. Pair formation and unpacking preserve
the order of the two children. -/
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
open Wire.Replay.Honest (root input)
open Source.Code (Entry Path Total)
namespace Commit

namespace Node
open WhirMultiProof (node)
open TranscriptFrame (littleEndian)

def fromFn (p : Body) (fuel : ℕ) (env : V) (j : ℕ) :=
  Code.evaluate (Code.plain (fun _ _ => none)) p fuel
    [single env,single (.word j)]

def two (x : V) := Cell.pair (x.field 0) (x.field 1)
def one (x : V) := single (x.field 0)

def group (v : V) := collect 8 fun j => (fromFn Code.treePair 3 v j).map two
def unwrap (v : V) := collect 8 fun j => (fromFn Code.treeUnwrap 3 v j).map two
def wrap (v : V) := collect 8 fun j => (fromFn Code.treeWrap 2 v j).map one

abbrev Children := ℕ → Digest

def paired (d : Digest → V) (xs : Children) :=
  array 8 fun j => Cell.pair (d (xs (2*j))) (d (xs (2*j+1)))

theorem group_eq (xs : Children) :
    group (array 16 (digest ∘ xs)) = some (paired digest xs) := by
  apply collect_eq
  intro j hi
  interval_cases j <;> rfl

theorem unwrap_eq (xs : Children) :
    unwrap (paired digest xs) = some (paired rawDigest xs) := by
  apply collect_eq
  intro j hi
  interval_cases j <;> rfl

theorem wrap_eq (xs : Children) :
    wrap (array 8 (rawDigest ∘ xs)) = some (array 8 (digest ∘ xs)) := by
  apply collect_eq
  intro j hi
  interval_cases j <;> rfl

end Node

end Commit
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
