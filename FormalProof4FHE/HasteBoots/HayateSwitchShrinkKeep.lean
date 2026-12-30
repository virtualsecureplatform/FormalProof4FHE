module
public import FormalProof4FHE.HasteBoots.HayateSwitchShrinkPower
public import FormalProof4FHE.HasteBoots.HayateSwitchShrinkExplicit

@[expose] public section
/-! After the last geometric term, ilog2 gives exactly the number
of low factors that the tensor loop must preserve. -/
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
variable (i : ℕ)

theorem power_bits (h : i < q.heap.powers) (n : ℕ) (lt : n ≤ q.d) :
    Path (q.powerAt i 0) (10*n) (q.powerAt i n) := by
  induction n with
  | zero => exact fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  | succ n ih =>
    rw [Nat.mul_succ]
    exact (ih (Nat.le_of_succ_le lt)).trans (q.power_step i n h lt)

theorem power_end : Path (q.powerAt i q.d) 3 (q.powerStart (i+1)) := by
  let e := q.powerAt i q.d 35 [(62,.absent)]
  have step : Path (q.powerAt i q.d) 1 e := by
    intro b
    let m := (q.powerAt i q.d).before vm Code.fold b 0
    change Code.Entry.has _ (Code.resume 62 35 (if q.d < q.d then
      some (.present (weight q.z q.d),m.write 61 (.iter q.d (weight q.z) (q.d+1)))
      else some (.absent,m)))
    rw [ite_eq_right (Nat.lt_irrefl _)]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  exact step.trans (k := 2) fun _ => ⟨rfl,q.final_scale i,rfl,rfl,rfl,rfl,rfl,trivial⟩

def powerCost := 5+10*q.d+3

theorem power_rows (ok : q.Fits) (le : i ≤ q.heap.powers) :
    Path q.initial (14+q.powerCost*i) (q.powerStart i) := by
  induction i with
  | zero =>
    have eq : q.donePowers 0 = q.heap := by simp [donePowers]
    rw [powerStart,eq]
    exact q.explicit_path ok
  | succ i ih =>
    rw [Nat.mul_succ,← Nat.add_assoc]
    exact (ih (Nat.le_of_succ_le le)).trans
      (((q.power_begin i le).trans (q.power_bits i le _ le_rfl)).trans (q.power_end i))

def geometric := q.donePowers q.heap.powers

theorem enter_terms (ok : q.Fits) :
    Path (q.powerStart q.heap.powers) 5 (q.termLoop q.geometric 0) := by
  let n := q.heap.powers
  let e := q.powerLoop q.geometric n 24 [(50,.absent)]
  have take : Path (q.powerStart n) 1 e := by
    intro b
    let m := (q.powerStart n).before vm Code.fold b 0
    change Code.Entry.has _ (Code.resume 50 24 (if n < n then
      some (.present (pRef n),m.write 49 (.iter n pRef (n+1))) else some (.absent,m)))
    rw [ite_eq_right (Nat.lt_irrefl _)]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  let f : Frame := ⟨28,[(1,.ptr owner),(3,q.point),(owner,q.updated),(80,.word q.m)],q.geometric⟩
  have read : Path e 2 f := by
    intro b
    let m := e.before vm Code.fold b 1
    change Code.Entry.has _ (Code.resume 80 28
      (if q.k = 0 then none else some (.word q.k.log2,m)))
    have key : q.k.log2 = q.m := by rw [ok.pow,Nat.log2_two_pow]
    rw [ite_eq_right (q.pos ok).ne',key]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  exact (take.trans read).trans (k := 2) fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

end Work

end Shrink

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
