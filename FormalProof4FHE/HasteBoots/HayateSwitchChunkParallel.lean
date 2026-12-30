module
public import FormalProof4FHE.HasteBoots.HayateSwitchChunkRows

@[expose] public section
/-! Rayon dispatch for 256-cell chunks, including a partial last
chunk. The index is a bijection between buffer positions and live
worker positions, so the merge does not depend on scheduling. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 450000
set_option exponentiation.threshold 1024

open HayateDesign NativeFields
open HayateGoldSix (K)
open HayateAffineFold HayateOrbit
open PublicCoin Wire Wire.Replay
open NativeRootMessage (Digest)
open Finset

namespace Chunk
variable {a : Setup} {j k : Fin 6} {d n : ℕ}


attribute [local irreducible] Job.apply

def dispatch : Machine K Buffer :=
  ⟨Code.sexticGlobal,fun id xs m =>
    match id,xs with
    | 263,[capture,arg] => (Job.apply capture arg m.state).map fun out =>
      (.empty,{m with state := out})
    | _,_ => none⟩

def invoke (capture arg : V) (b : Buffer) :=
  (Code.eval dispatch Code.foldMut 2 [capture,arg] b).map Prod.snd

theorem invoke_eq (q : Job) (ok : q.Fits) :
    invoke q.cap q.arg ⟨q.size,fun _ => 0⟩ = some (q.partialSum q.rows 0) := by
  let xs := [q.cap,q.arg]
  let buf : Buffer := ⟨q.size,fun _ => 0⟩
  let m := Code.before dispatch Code.foldMut 0 xs buf
  have step : Code.invoke dispatch Code.foldMut 1 xs buf =
      Code.resume 0 2 ((Job.apply q.cap q.arg buf).map fun out =>
        (.empty,{m with state := out})) := rfl
  unfold invoke Code.eval
  rw [Code.invoke_add _ _ 1 1,step,q.apply_eq ok]
  rfl

def blocks (k : ℕ) := (k+255)/256
def width (k i : ℕ) := min 256 (k-i*256)

theorem position_ext {n m : ℕ} {x : Fin n} {y : Fin m}
    (size : n = m) (same : x.val = y.val) : HEq x y := by
  subst m
  exact heq_of_eq (Fin.ext same)

def split (k : ℕ) :
    Fin k ≃ (Σ i : Fin (blocks k), Fin (width k i)) where
  toFun j := ⟨⟨j.val/256,by unfold blocks; omega⟩,
    ⟨j.val%256,by simp only [width]; omega⟩⟩
  invFun p := ⟨p.1.val*256 + p.2.val,by
    have lt := p.2.isLt
    unfold width at lt
    omega⟩
  left_inv j := by apply Fin.ext; simp only; omega
  right_inv := by
    rintro ⟨i,j⟩
    have lt := j.isLt
    unfold width at lt
    apply Sigma.ext
    · apply Fin.ext
      dsimp
      omega
    · apply position_ext
      · congr 1
        dsimp
        omega
      · dsimp
        omega

def worker (k i : ℕ) (capture : V) (x : K) :=
  invoke capture (.pair (.pair (.word i) (.ptr owner)) .empty)
    ⟨width k i,fun _ => x⟩

def parallel (k : ℕ) (capture : V) (x : K) : Option (Fin k → K) :=
  let results := fun i => worker k i capture x
  if ∀ i : Fin (blocks k), (results i).isSome then
    some (fun j =>
      let pos := split k j
      ((results pos.1.val).getD ⟨0,fun _ => 0⟩).get pos.2.val)
  else none

def block (k n : ℕ) (w src : Fn) (i : ℕ) : Job :=
  ⟨k,n,i,width k i,w,src⟩

def capture (k n : ℕ) (w src : Fn) := (block k n w src 0).cap

variable {k : ℕ} (w src : Fn)

theorem block_fits (pos : 0 < k) (small : k < 2^64) (n : ℕ) (i : Fin (blocks k)) :
    (block k n w src i).Fits := by
  refine ⟨pos,?_,small⟩
  have lt := i.isLt
  unfold blocks at lt
  change i.val*256 + min 256 (k-i.val*256) ≤ k
  omega

def sum (k n : ℕ) (w src : Fn) (j : Fin k) :=
  ∑ i ∈ range n, w i * src (i*k+j.val)

attribute [local irreducible] invoke

theorem parallel_eq (pos : 0 < k) (small : k < 2^64) (n : ℕ) :
    parallel k (capture k n w src) 0 = some (sum k n w src) := by
  have one (i : Fin (blocks k)) :
      worker k i (capture k n w src) 0 =
        some ((block k n w src i).partialSum n 0) :=
    invoke_eq _ (block_fits w src pos small n i)
  have all : ∀ i : Fin (blocks k), (worker k i (capture k n w src) 0).isSome := by
    intro i
    rw [one]
    rfl
  unfold parallel
  dsimp only
  rw [ite_eq_left all]
  congr 1
  funext j
  let p := split k j
  rw [one]
  have lt := p.2.isLt
  change (if p.2.val < width k p.1 then
    (block k n w src p.1).total (if p.2.val < 0 then n+1 else n) p.2 else 0) = _
  rw [ite_eq_left lt,ite_eq_right (Nat.not_lt_zero _)]
  have addr : p.1.val*256 + p.2.val = j.val :=
    congrArg Fin.val ((split k).symm_apply_apply j)
  simp only [Job.total,Job.term,Job.pos,Job.start,block,addr,sum]

end Chunk

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
