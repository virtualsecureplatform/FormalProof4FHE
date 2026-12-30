module
public import FormalProof4FHE.HasteBoots.HayateSwitchFinishExpand

@[expose] public section
/-! Accumulate the expanded term with the extracted reference zip and advance to the next tensor. -/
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

def tensorPairs := zip (ptr 2) (vals w.k (w.t i).value)

def adding (pc : ℕ := 76) (extra : Live Data := []) : Frame :=
  ⟨pc,[(1,w.input),(2,arr w.k (plus (w.result i) (w.t i).value j)),
    (15,arr w.k (w.t i).value),(21,.iter w.ts.length w.term (i+1)),(22,.present (w.term i)),
    (77,.iter w.k (w.tensorPairs i) j)] ++ extra,()⟩

theorem add_start : Path (w.expanded i) 5 (w.adding i 0) := by
  let e := w.onTerm i 64 (w.t i).value [(71,.iter w.k (w.tensorPairs i) 0)]
  have zipped : Path (w.expanded i) 3 e := by
    intro b
    let m := (w.expanded i).before vm Code.finish b 2
    change Code.Entry.has _ (Code.resume 71 64
      (some (.iter (min w.k w.k) (w.tensorPairs i) 0,m)))
    rw [min_self]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  have eq : plus (w.result i) (w.t i).value 0 = w.result i := by funext t; simp [plus]
  rw [adding,eq]
  exact zipped.trans (k := 2) fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem add_step (lt : j < w.k) : Path (w.adding i j) 4 (w.adding i (j+1)) := by
  let e : Frame := ⟨81,[(1,w.input),(2,arr w.k (plus (w.result i) (w.t i).value j)),
    (15,arr w.k (w.t i).value),(21,.iter w.ts.length w.term (i+1)),(22,.present (w.term i)),
    (77,.iter w.k (w.tensorPairs i) (j+1)),
    (78,.present (.pair (ptr 2 j) (ext ((w.t i).value j))))],()⟩
  have take : Path (w.adding i j) 1 e := by
    intro b
    let m := (w.adding i j).before vm Code.finish b 0
    let f := w.tensorPairs i
    change Code.Entry.has _ (Code.resume 78 81 (if j < w.k then
      some (.present (f j),m.write 77 (.iter w.k f (j+1))) else some (.absent,m)))
    have hit : f j = .pair (ptr 2 j) (ext ((w.t i).value j)) := by
      dsimp only [f,tensorPairs,zip,vals]
      rw [ite_eq_left lt]
    rw [ite_eq_left lt,hit]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  have write : Path e 2 (w.adding i (j+1) 89) := by
    intro b
    let m := e.before vm Code.finish b 1
    change Code.Entry.has _ (Code.resume 84 89 (update m 2 j (· + (w.t i).value j)))
    rw [plus_eq (w.result i) (w.t i).value _ lt _ rfl]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  exact (take.trans write).trans (k := 1) fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem add_all (le : j ≤ w.k) : Path (w.adding i 0) (4*j) (w.adding i j) := by
  induction j with
  | zero => exact fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  | succ j ih =>
    rw [Nat.mul_succ]
    exact (ih (Nat.le_of_succ_le le)).trans (w.add_step i j le)

theorem add_end (h : i < w.ts.length) : Path (w.adding i w.k) 4 (w.terms (i+1)) := by
  let e := w.adding i w.k 81 [(78,.absent)]
  have done : Path (w.adding i w.k) 1 e := by
    intro b
    let m := (w.adding i w.k).before vm Code.finish b 0
    let f := w.tensorPairs i
    change Code.Entry.has _ (Code.resume 78 81 (if w.k < w.k then
      some (.present (f w.k),m.write 77 (.iter w.k f (w.k+1))) else some (.absent,m)))
    rw [ite_eq_right (Nat.lt_irrefl _)]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  rw [terms,temp_succ]
  refine done.trans (k := 3) fun _ => ⟨rfl,rfl,rfl,?_,rfl,rfl,trivial⟩
  change arr w.k (plus (w.result i) (w.t i).value w.k) = arr w.k (w.result (i+1))
  rw [w.term_succ i h]
  exact arr_congr fun j lt => ite_eq_left lt

def termCost := 7+costBits w.m+3+5+4*w.k+4

theorem all_terms (ok : w.Fits) (le : i ≤ w.ts.length) :
    Path (w.terms 0) (w.termCost*i) (w.terms i) := by
  induction i with
  | zero => exact fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  | succ i ih =>
    rw [Nat.mul_succ]
    exact (ih (Nat.le_of_succ_le le)).trans
      ((((w.expand i ok le).trans (w.add_start i)).trans
        (w.add_all i _ le_rfl)).trans (w.add_end i le))

end Work

end Finish

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
