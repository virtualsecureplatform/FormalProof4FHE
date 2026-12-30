module
public import FormalProof4FHE.HasteBoots.HayateSwitchCommitLeafHash
public import FormalProof4FHE.HasteBoots.HayateSwitchSpongeWideBatch

@[expose] public section
/-! The eight completed leaf buffers all have the same length.
The capacity used to allocate them also places them in the domain
of the actual eight-input body, including its last while test. -/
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

open Commit.Leaf (Work messages)
open Shake (same atOr)

variable (x : Work) (f : Commit.Store)

theorem leafMessages :
    messages (x.completed f 8) = Shake.tab x.message := by
  unfold messages Shake.tab
  apply congrArg List.ofFn
  funext i
  rw [Commit.Leaf.Work.completed,ite_eq_left i.isLt]
  rfl

theorem firstLength : firstLen (Shake.tab x.message) = 24+8*x.w := by
  change ((List.ofFn fun i : Fin 8 => x.message i.val)[0]?.getD []).length = _
  rw [List.getElem?_ofFn,dite_eq_left (by decide : 0 < 8)]
  simp only [Option.getD_some,Commit.Leaf.Work.message,leaf_length,Nat.mul_comm]

theorem uniformLeaves : same (Shake.tab x.message) = true := by
  rw [same,List.all_eq_true]
  intro u hu
  apply decide_eq_true
  change u.length = firstLen (Shake.tab x.message)
  rw [firstLength]
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hu
  rw [Commit.Leaf.Work.message,leaf_length,Nat.mul_comm]

theorem leafBatch (k : Kernel W) (cap : 24+8*x.w < 2^63) :
    let xs := messages (x.completed f 8)
    same xs = true ∧ (primitive k).eight xs = (batch k xs).getD [] ∧
      batch k xs = some (xs.map k.hash) := by
  rw [leafMessages]
  have h : firstLen (Shake.tab x.message) < 2^63 := by rw [firstLength]; exact cap
  exact ⟨uniformLeaves x,representable k _ (Shake.tab_len _) (uniformLeaves x) h,
    batch_eq k (Shake.tab_len _) (uniformLeaves x) (by omega)⟩

end Wide

end Sponge
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
