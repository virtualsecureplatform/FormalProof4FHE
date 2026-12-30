module
public import FormalProof4FHE.HasteBoots.HayateSwitchFinishWorker

@[expose] public section
/-! The extracted callback adds the current scale before multiplying by its base. -/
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

namespace Finish
variable {a : Setup} {j k : Fin 6} {d n : ℕ}

namespace Worker
variable (k : ℕ) (xs : List Pow) (i j : ℕ)


theorem prepare : Path (start k xs) 4 (outer k xs 0) := by
  intro b
  have eq : prior xs 0 = fun _ => 0 := by funext t; simp [prior,geo]
  rw [outer,eq]
  exact ⟨rfl,rfl,rfl,rfl,trivial⟩

theorem begin_row (h : i < xs.length) :
    Path (outer k xs i) 4 (inner k xs i 0) := by
  let e : Frame := ⟨10,[(4,arr k (prior xs i)),(9,.iter xs.length (powerAt xs) (i+1)),
    (10,.present (powerAt xs i))],()⟩
  have take : Path (outer k xs i) 1 e := by
    intro b
    let m := (outer k xs i).before vm Code.partialSum b 0
    change Code.Entry.has _ (Code.resume 10 10 (if i < xs.length then
      some (.present (powerAt xs i),m.write 9 (.iter xs.length (powerAt xs) (i+1)))
      else some (.absent,m)))
    rw [ite_eq_left h]
    exact ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩
  rw [inner,progress_zero,show (u xs i).value 0 = (u xs i).scale by simp [Power.value]]
  exact take.trans (k := 3) fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem fetch (lt : j < k) : Path (inner k xs i j) 1 (read k xs i j) := by
  intro b
  let m := (inner k xs i j).before vm Code.partialSum b 0
  change Code.Entry.has _ (Code.resume 19 16 (if j < k then
    some (.present (ptr 4 j),m.write 18 (.iter k (ptr 4) (j+1))) else some (.absent,m)))
  rw [ite_eq_left lt]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem step (lt : j < k) : Path (inner k xs i j) 5 (inner k xs i (j+1)) := by
  let e : Frame := ⟨19,[(4,arr k (progress xs i (j+1))),(9,.iter xs.length (powerAt xs) (i+1)),
    (14,base (u xs i).x),(15,ext ((u xs i).value j)),(18,.iter k (ptr 4) (j+1))],()⟩
  have inc : Path (read k xs i j) 2 e := by
    intro b
    let m := (read k xs i j).before vm Code.partialSum b 1
    change Code.Entry.has _ (Code.resume 24 19 (update m 4 j (· + (u xs i).value j)))
    rw [write k xs i j _ rfl lt]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  refine ((fetch k xs i j lt).trans inc).trans (k := 2)
    fun _ => ⟨rfl,rfl,rfl,rfl,rfl,?_,rfl,trivial⟩
  exact congrArg ext (recurrence xs i j)

theorem cells (le : j ≤ k) : Path (inner k xs i 0) (5*j) (inner k xs i j) := by
  induction j with
  | zero => exact fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  | succ j ih =>
    rw [Nat.mul_succ]
    exact (ih (Nat.le_of_succ_le le)).trans (step k xs i j le)

theorem end_row (h : i < xs.length) :
    Path (inner k xs i k) 3 (outer k xs (i+1)) := by
  let e := inner k xs i k 16 [(19,.absent)]
  have done : Path (inner k xs i k) 1 e := by
    intro b
    let m := (inner k xs i k).before vm Code.partialSum b 0
    change Code.Entry.has _ (Code.resume 19 16 (if k < k then
      some (.present (ptr 4 k),m.write 18 (.iter k (ptr 4) (k+1))) else some (.absent,m)))
    rw [ite_eq_right (Nat.lt_irrefl _)]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  exact done.trans (k := 2) fun _ => ⟨rfl,rfl,progress_full k xs i h,rfl,trivial⟩

end Worker

end Finish

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
