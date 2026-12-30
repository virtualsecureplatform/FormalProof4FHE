module
public import FormalProof4FHE.HasteBoots.HayateSwitchExpandStores

@[expose] public section
/-! The outer loop advances exactly one bit at a time. The number of
steps is independent of the field values and accounts for the nested loop. -/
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

namespace Expansion
variable {a : Setup} {j k : Fin 6} {d n : ℕ}
variable (z : Fn) {u : ℕ}

def round (d u : ℕ) : Round :=
  ⟨2^u,coeff z u,z u,.iter d (vals d z) (u+1)⟩

def point (d u : ℕ) : Entry :=
  ⟨12,[(2,arr (2^u) (coeff z u)),(8,.iter d (vals d z) (u+1)),
    (9,.present (.custom (z u)))],()⟩

theorem take (h : u < d) : Path (outer z d u) 1 (point z d u) := by
  intro b
  let m := (outer z d u).before vm Code.equality b 0
  change Code.Entry.has _ (Code.resume 9 12
    (if u < d then some (.present (vals d z u),m.write 8 (.iter d (vals d z) (u+1)))
     else some (.absent,m)))
  rw [ite_eq_left h,vals,ite_eq_left h]
  exact ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem double (cap : 2^u*2 < 2^64) :
    Path (point z d u) 6 ((round z d u).loop 0) := by
  intro b
  refine ⟨rfl,rfl,?_,rfl,rfl,rfl,rfl,trivial⟩
  let len := (2^u*2) % 2^64
  change Cell.vector len (grow (2^u) (vals (2^u) (coeff z u)) len 0) =
    .vector (2^u*2) (partialCells (2^u) (coeff z u) (z u) 0)
  rw [show len = 2^u*2 from Nat.mod_eq_of_lt cap,grow_eq _ _ (z u)]

theorem finish (d u : ℕ) : (round z d u).done = outer z d (u+1) := by
  unfold Round.done outer round Round.buf arr
  dsimp only
  rw [full_row,pow_succ,List.append_nil]

theorem next_point (h : u < d) (lt : d < 64) :
    Path (outer z d u) (7+8*2^u+3) (outer z d (u+1)) := by
  have cap : 2^u*2 < 2^64 := by
    rw [← pow_succ]
    exact Nat.pow_lt_pow_right (by decide) (lt_of_le_of_lt h lt)
  let q := round z d u
  rw [← finish]
  exact (((take z h).trans (double z cap)).trans (q.steps cap _ le_rfl)).trans q.last

def fuel : ℕ → ℕ
  | 0 => 5
  | i+1 => fuel i + (7+8*2^i+3)

theorem all_points (lt : d < 64) (u : ℕ) (le : u ≤ d) :
    Path (initial z d) (fuel u) (outer z d u) := by
  induction u with
  | zero => exact init z d
  | succ u ih => exact (ih (Nat.le_of_succ_le le)).trans (next_point z le lt)

theorem terminal (d : ℕ) : Code.Total vm Code.equality (outer z d d) 3
    (fun v _ => v = arr (2^d) (coeff z d)) := by
  let e := outer z d d 12 [(9,.absent)]
  have step : Path (outer z d d) 1 e := by
    intro b
    let m := (outer z d d).before vm Code.equality b 0
    change Code.Entry.has _ (Code.resume 9 12
      (if d < d then some (.present (vals d z d),m.write 8 (.iter d (vals d z) (d+1)))
       else some (.absent,m)))
    rw [ite_eq_right (Nat.lt_irrefl _)]
    exact ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩
  exact (Code.Total.returned (n := 2) (v := arr (2^d) (coeff z d))
    (s := ()) (fun _ => rfl) rfl).after step le_rfl

def execute (d : ℕ) (z : Fn) :=
  Code.evaluate sourceVM Code.equality (fuel d + 3) [arr d z]

theorem execute_eq (lt : d < 64) : execute d z = some (arr (2^d) (coeff z d)) := by
  have done := (terminal z d).after (all_points z lt _ le_rfl) le_rfl
  obtain ⟨v,h,run,hv⟩ := done.use (o := .atBlock 0 (Code.args [arr d z] ())) ⟨rfl,rfl,rfl,trivial⟩
  rw [execute,sourceVM_eq]
  unfold Code.evaluate Code.eval Code.invoke
  rw [run,hv]
  rfl

end Expansion

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
