module
public import FormalProof4FHE.HasteBoots.HayateSwitchShrinkCalls

@[expose] public section
/-! The length assertion, parallel for_each and transfer to Cow::Owned
in the fold helper. The new buffer has exactly the child dimension. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

open HayateDesign NativeFields
open HayateGoldSix (K)
open HayateAffineFold HayateOrbit
open PublicCoin Wire Wire.Replay
open NativeRootMessage (Digest)
open Finset

namespace Shrink
variable {a : Setup} {j k : Fin 6} {d n : ℕ}

namespace Work
variable (q : Work)
attribute [local irreducible] equality transform Chunk.parallel

def eqAt (pc : ℕ) : Frame :=
  ⟨pc,q.initial.live ++ [(4,values (2^q.d) q.weights)],q.heap⟩

def allocated : Frame :=
  ⟨19,q.initial.live ++ [(29,q.output)],q.heap⟩

theorem equalities (ok : q.Fits) : Path q.initial 1 (q.eqAt 2) := by
  intro b
  let m := q.initial.before vm Code.fold b 0
  change Code.Entry.has _ (Code.resume 4 2 ((equality q.d q.z).map (·,m)))
  rw [equality_eq _ _ ok.bits]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem assert_len (ok : q.Fits) : Path (q.eqAt 2) 4 (q.eqAt 9) := by
  intro b
  let m := (q.eqAt 2).before vm Code.fold b 3
  change Code.Entry.has _ (.atBlock (if decide (q.len = (q.k*2^q.d) % 2^64) then 9 else 10) m)
  have len : q.len = (q.k*2^q.d) % 2^64 := by
    rw [Nat.mul_comm]
    exact (Nat.mod_eq_of_lt ok.small).symm
  rw [decide_eq_true len]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem compute (ok : q.Fits) : Path (q.eqAt 9) 6 q.allocated := by
  intro b
  let m := (q.eqAt 9).before vm Code.fold b 5
  change Code.Entry.has _ (Code.resume 33 19
    (if q.len = 2^q.d*q.k ∧ q.k = q.k then transform m 29 q.k (2^q.d) q.weights q.src 0
     else none))
  rw [ite_eq_left ⟨rfl,rfl⟩,transform,Chunk.parallel_eq _ _ (q.pos ok) (q.size ok)]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem replace : q.original.replace [0] (owned q.output) = q.updated := by
  change Cell.data 0 _ = Cell.data 0 _
  congr 1
  funext i
  match i with
  | 0 | 1 | 2 | 3 | _+4 => rfl

theorem install : Path q.allocated 3 (q.powerLoop q.heap 0) := by
  intro b
  refine ⟨rfl,rfl,rfl,rfl,rfl,?_,rfl,trivial⟩
  let m := q.allocated.before vm Code.fold b 0
  have v : m.slots 45 = owned q.output := by
    change Cell.data 1 _ = Cell.data 1 _
    congr 1
    funext i
    cases i <;> rfl
  change q.original.replace [0] (m.slots 45) = q.updated
  rw [v,q.replace]

theorem explicit_path (ok : q.Fits) : Path q.initial 14 (q.powerLoop q.heap 0) :=
  (((q.equalities ok).trans (q.assert_len ok)).trans (q.compute ok)).trans q.install

end Work

end Shrink

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
