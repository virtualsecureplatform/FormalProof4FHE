module
public import FormalProof4FHE.HasteBoots.HayateSwitchFinishDispatch

@[expose] public section
/-! Walk the owned zip, add each collected row and return to the power iterator. -/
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

namespace Work
variable (w : Work)
variable (i j : ℕ)

def powerPairs := zip (ptr 2) (vals w.k (w.partialVec i))

def pending : Frame :=
  ⟨58,[(2,arr w.k (w.total i)),(99,.iter w.cs.length w.allSums (i+1)),
       (100,.present (arr w.k (w.partialVec i)))],()⟩

def combining (pc : ℕ := 87) (extra : Live Data := []) : Frame :=
  ⟨pc,[(2,arr w.k (plus (w.total i) (w.partialVec i) j)),
    (99,.iter w.cs.length w.allSums (i+1)),(100,.present (arr w.k (w.partialVec i))),
    (112,.iter w.k (w.powerPairs i) j)] ++ extra,()⟩

theorem take_sum (h : i < w.cs.length) : Path (w.powers i) 1 (w.pending i) := by
  intro b
  let m := (w.powers i).before vm Code.finish b 0
  change Code.Entry.has _ (Code.resume 100 58 (if i < w.cs.length then
    some (.present (w.allSums i),m.write 99 (.iter w.cs.length w.allSums (i+1)))
    else some (.absent,m)))
  rw [ite_eq_left h,show w.allSums i = _ from w.sum_at i h]
  exact ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem start_sum (h : i < w.cs.length) : Path (w.powers i) 7 (w.combining i 0) := by
  let e : Frame := ⟨80,[(2,arr w.k (w.total i)),(99,.iter w.cs.length w.allSums (i+1)),
    (100,.present (arr w.k (w.partialVec i))),(106,.iter w.k (w.powerPairs i) 0)],()⟩
  have zipped : Path (w.pending i) 4 e := by
    intro b
    let m := (w.pending i).before vm Code.finish b 3
    change Code.Entry.has _ (Code.resume 106 80
      (some (.iter (min w.k w.k) (w.powerPairs i) 0,m)))
    rw [min_self]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  have eq : plus (w.total i) (w.partialVec i) 0 = w.total i := by funext t; simp [plus]
  rw [combining,eq]
  exact ((w.take_sum i h).trans zipped).trans (k := 2) fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem sum_step (lt : j < w.k) : Path (w.combining i j) 4 (w.combining i (j+1)) := by
  let e : Frame := ⟨92,[(2,arr w.k (plus (w.total i) (w.partialVec i) j)),
    (99,.iter w.cs.length w.allSums (i+1)),(100,.present (arr w.k (w.partialVec i))),
    (112,.iter w.k (w.powerPairs i) (j+1)),
    (113,.present (.pair (ptr 2 j) (ext (w.partialVec i j))))],()⟩
  have take : Path (w.combining i j) 1 e := by
    intro b
    let m := (w.combining i j).before vm Code.finish b 0
    let f := w.powerPairs i
    change Code.Entry.has _ (Code.resume 113 92 (if j < w.k then
      some (.present (f j),m.write 112 (.iter w.k f (j+1))) else some (.absent,m)))
    have hit : f j = .pair (ptr 2 j) (ext (w.partialVec i j)) := by
      dsimp only [f,powerPairs,zip,vals]
      rw [ite_eq_left lt]
    rw [ite_eq_left lt,hit]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  have write : Path e 2 (w.combining i (j+1) 97) := by
    intro b
    let m := e.before vm Code.finish b 1
    change Code.Entry.has _ (Code.resume 119 97 (update m 2 j (· + w.partialVec i j)))
    rw [plus_eq (w.total i) (w.partialVec i) _ lt _ rfl]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  exact (take.trans write).trans (k := 1) fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem sum_cells (le : j ≤ w.k) : Path (w.combining i 0) (4*j) (w.combining i j) := by
  induction j with
  | zero => exact fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  | succ j ih =>
    rw [Nat.mul_succ]
    exact (ih (Nat.le_of_succ_le le)).trans (w.sum_step i j le)

theorem sum_end (h : i < w.cs.length) : Path (w.combining i w.k) 5 (w.powers (i+1)) := by
  let e := w.combining i w.k 92 [(113,.absent)]
  have done : Path (w.combining i w.k) 1 e := by
    intro b
    let m := (w.combining i w.k).before vm Code.finish b 0
    let f := w.powerPairs i
    change Code.Entry.has _ (Code.resume 113 92 (if w.k < w.k then
      some (.present (f w.k),m.write 112 (.iter w.k f (w.k+1))) else some (.absent,m)))
    rw [ite_eq_right (Nat.lt_irrefl _)]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  refine done.trans (k := 4) fun _ => ⟨rfl,rfl,?_,rfl,trivial⟩
  change arr w.k (plus (w.total i) (w.partialVec i) w.k) = arr w.k (w.total (i+1))
  rw [w.total_succ i h]
  exact arr_congr fun j lt => ite_eq_left lt

def sumCost := 7+4*w.k+5

theorem all_sums (le : i ≤ w.cs.length) :
    Path (w.powers 0) (w.sumCost*i) (w.powers i) := by
  induction i with
  | zero => exact fun _ => ⟨rfl,rfl,rfl,rfl,trivial⟩
  | succ i ih =>
    rw [Nat.mul_succ]
    exact (ih (Nat.le_of_succ_le le)).trans
      (((w.start_sum i le).trans (w.sum_cells i _ le_rfl)).trans (w.sum_end i le))

end Work

end Finish

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
