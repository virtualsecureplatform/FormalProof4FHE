module
public import FormalProof4FHE.HasteBoots.HayateSwitchCommitPacked
public import FormalProof4FHE.HasteBoots.HayateSwitchSpongeTagHash

@[expose] public section
/-! The tree constructor's tagged callback executes the body on the
eight raw child pairs. Both conversions require the corresponding
array shape, and the parent indices do not wrap on this call path. -/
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

open Commit (rawDigest array crop crop_eq array_congr)
open Commit.Node (Children paired outputs Correct Tagged)

def decode : Commit.V → Option Digest
  | .custom (.digest d) => some d
  | _ => none

def pairAt (f : Commit.Store) (j : ℕ) : Option (Digest × Digest) := do
  let a ← decode ((f j).field 0)
  let b ← decode ((f j).field 1)
  pure (a,b)

def entry (f : Commit.Store) (j : ℕ) := (pairAt f j).getD (fun _ => 0,fun _ => 0)

def returned (ds : Vector Digest) : Commit.V :=
  array 8 fun j => if h : j < 8 then rawDigest (ds ⟨j,h⟩) else .empty

def adapter (k : Kernel W) : Tagged := fun l i v => do
  let .vector 8 f := v | none
  if ∀ j, j < 8 → (pairAt f j).isSome then
    (execute k ⟨l,i,entry f⟩).map returned
  else none

def pairsOf (xs : Children) : Commit.Store :=
  crop 8 (fun j => .pair (rawDigest (xs (2*j))) (rawDigest (xs (2*j+1))))

theorem pairAt_eq (xs : Children) {j : ℕ} (hj : j < 8) :
    pairAt (pairsOf xs) j = some (xs (2*j),xs (2*j+1)) := by
  rw [pairAt,pairsOf,crop_eq _ hj]
  rfl

theorem adapter_correct (k : Kernel W) (hz : k.ZeroMix) : Correct (adapter k) k.hash := by
  intro l i _ hi xs
  have ok : ∀ j, j < 8 → (pairAt (pairsOf xs) j).isSome = true := by
    intro j hj
    rw [pairAt_eq _ hj]
    rfl
  change (if ∀ j, j < 8 → (pairAt (pairsOf xs) j).isSome then
    (execute k ⟨l,i,entry (pairsOf xs)⟩).map returned else none) = _
  rw [ite_eq_left ok,hash_eq k _ hz,Option.map_some]
  apply congrArg some
  apply array_congr
  intro j hj
  simp only [dite_eq_left hj,Function.comp_apply,outputs,message,address,entry,pairAt_eq _ hj,
    Nat.mod_eq_of_lt (by omega : j < 2^32),
    Nat.mod_eq_of_lt (by omega : i+j < 2^32),Option.getD_some]

theorem concrete_correct (perm : Lane Chunk → Lane Chunk) :
    Correct (adapter (concrete perm)) (concrete perm).hash :=
  adapter_correct _ (concrete_zero perm)

end Tag

end Sponge
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
