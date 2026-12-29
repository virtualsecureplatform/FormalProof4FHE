module
public import FormalProof4FHE.HasteBoots.HayateLoop
public import FormalProof4FHE.HasteBoots.HayateSparse

@[expose] public section
/-!
# BatchFold replay from the submitted messages

No challenge values or hidden rows are included in the submitted
batch. The verifier draws γ, then ρ, then one scalar per variable.
The tests are computed from the received word list and the current
state, before the corresponding scalar is read.
-/
namespace FormalProof4FHE.HasteBoots.HayateBatchScript

open HayateGoldSix (K)
open HayateProfiles (Tape)
open HayateBatchFold HayateQuantumBatchFold HayateBundles HayateSparse HayateScript
open HayateChecks (Log draw)
open HayateLoop (Tests loop)
open Finset
open scoped Classical
noncomputable section

set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

def bill (d : ℕ) : List Bool := true :: List.replicate (d+1) false

structure Batch (d s m r q w : ℕ) where
  req : Requests K s m r q w
  sent : Fin d → K × K
  opened : Fin r → K
  terms : m ≤ 320*1024+96
  queries : q ≤ 2^64
  width : w ≤ 8

namespace Batch

variable {n d s m r q w : ℕ} (b : Batch d s m r q w) (a : Code n d) (ys : Matrix n r)

def trace (raw : Fin (d+2) → Tape) : Trace d s m r q w := ⟨b.req,b.sent,b.opened,raw⟩

theorem causal (i : Fin (d+2)) (x y : Fin (d+2) → Tape)
    (same : ∀ j, j.val < i.val → x j = y j) :
    (b.trace x).risk a ys i = (b.trace y).risk a ys i := by
  have h (u : Tuple r) : (b.trace x).read (Trace.rows (d := d) u) i.val =
      (b.trace y).read (Trace.rows (d := d) u) i.val := by
    apply (verifier mark).causal
    intro j hj _
    exact congrArg HayateQuantumFold.scalar (same j hj)
  simp only [Trace.risk,h]

theorem small (x : Fin (d+2) → Tape) (i : Fin (d+1)) :
    (univ.filter ((b.trace x).risk a ys i.succ)).card ≤ 2^88 := by
  refine ((b.trace x).count _ _ i.succ).trans ?_
  have := b.terms
  unfold degree
  simp only [Fin.val_succ,Nat.succ_ne_zero,↓reduceIte]
  split <;> omega

def tail (x : Tape) : Tests (d+1) := fun i xs =>
  HayateLoop.scalar _ (b.small a ys (Fin.cons x xs) i)

theorem prior (x : Tape) : HayateLoop.causal (b.tail a ys x) := by
  intro i u v same
  apply congrArg draw
  apply b.causal
  intro j
  cases j using Fin.cases with
  | zero => simp
  | succ j => simpa using same j

def first := (b.trace 0).test a ys b.terms b.queries b.width 0

def program : Script (Trace d s m r q w) (bill d) :=
  (Script.wide (b.first a ys)).bind fun x =>
    (loop (d+1) (b.tail a ys x)).map (fun xs => b.trace (Fin.cons x xs))

theorem recorded {log : Log} {p : Trace d s m r q w}
    (pass : Runs log (b.program a ys) p) :
    p.req = b.req ∧ p.sent = b.sent ∧ p.opened = b.opened ∧
      ∀ i, log (p.raw i) (draw (p.risk a ys i)) := by
  unfold program at pass
  obtain ⟨x,hx,h⟩ := Runs.bind pass
  obtain ⟨xs,hxs,rfl⟩ := Runs.map h
  refine ⟨rfl,rfl,rfl,?_⟩
  intro i
  cases i using Fin.cases with
  | zero =>
    rw [b.causal a ys 0 _ 0 (by simp)]
    exact Runs.wide hx
  | succ i =>
    change log ((Fin.cons x xs : Fin (d+2) → Tape) i.succ) _
    rw [Fin.cons_succ]
    exact HayateLoop.recorded _ (b.prior a ys x) hxs i

end Batch

end
end FormalProof4FHE.HasteBoots.HayateBatchScript
