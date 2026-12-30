module
public import FormalProof4FHE.HasteBoots.HayateSwitchDifParallel

@[expose] public section
/-! The scatter operation has the same observable result for
every completion order covering the disjoint output tiles. This is
a theorem about buffer values, independent of a thread scheduler. -/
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
open Finset

namespace Dif
variable {a : Setup} {j k : Fin 6} {d n : ℕ}
open ConcreteNTTBitReverse (word)
open HayateKeyTransform (low highPart dif evaluation)
open WhirBooleanRows (join)
open Buffers

namespace Parallel


def publish (start n w : ℕ) (jobs : Jobs) (b : ℕ) (v : Row) : Row :=
  writeAt v (start+b*w) (width n w b) ((jobs b).getD (fun _ => 0))

def schedule (v : Row) (start n w : ℕ) (jobs : Jobs) (order : List ℕ) :=
  order.foldl (fun v b => publish start n w jobs b v) v

theorem in_tile (i start n w b : ℕ) (pos : 0 < w) :
    start+b*w ≤ i ∧ i < start+b*w+width n w b ↔
      start ≤ i ∧ i < start+n ∧ (i-start)/w = b := by
  constructor
  · unfold width
    intro h
    refine ⟨by omega,by omega,Nat.div_eq_of_lt_le (by omega) ?_⟩
    rw [Nat.succ_mul]
    omega
  · rintro ⟨lo,hi,rfl⟩
    have a := tile_index (n := n) pos (show i-start < n by omega)
    omega

theorem schedule_at (v : Row) (start n w : ℕ) (jobs : Jobs) (order : List ℕ)
    (pos : 0 < w) (i : ℕ) :
    schedule v start n w jobs order i =
      if start ≤ i ∧ i < start+n ∧ (i-start)/w ∈ order then
        assembled w jobs (i-start)
      else v i := by
  induction order generalizing v with
  | nil => simp [schedule]
  | cons b bs ih =>
    change schedule (publish start n w jobs b v) start n w jobs bs i = _
    rw [ih,publish,writeAt]
    simp only [in_tile i start n w b pos,List.mem_cons]
    by_cases h : (i-start)/w = b
    · subst b
      have shift : i-(start+(i-start)/w*w) = (i-start)%w := by
        rw [Nat.mod_eq_sub_div_mul,Nat.sub_sub]
      rw [shift]
      unfold assembled
      split_ifs <;> first | rfl | tauto
    · simp [h]

theorem schedule_eq (v : Row) (start n w : ℕ) (jobs : Jobs) (order : List ℕ)
    (pos : 0 < w) (have_all : Present n w jobs)
    (cover : ∀ b, b*w < n → b ∈ order) :
    scatter v start n w jobs = some (schedule v start n w jobs order) := by
  rw [scatter,ite_eq_left ⟨pos,have_all⟩]
  congr 1
  funext i
  rw [schedule_at _ _ _ _ _ _ pos,writeAt]
  by_cases h : start ≤ i ∧ i < start+n
  · have mem := cover _ (tile_index (n := n) pos (show i-start < n by omega)).1
    rw [ite_eq_left h,ite_eq_left ⟨h.1,h.2,mem⟩]
  rw [ite_eq_right h,ite_eq_right (fun t => h ⟨t.1,t.2.1⟩)]

theorem order_independent (v : Row) (start n w : ℕ) (jobs : Jobs) (a b : List ℕ)
    (pos : 0 < w) (have_all : Present n w jobs)
    (left : ∀ j, j*w < n → j ∈ a) (right : ∀ j, j*w < n → j ∈ b) :
    schedule v start n w jobs a = schedule v start n w jobs b :=
  Option.some.inj ((schedule_eq _ _ _ _ _ _ pos have_all left).symm.trans
    (schedule_eq _ _ _ _ _ _ pos have_all right))

end Parallel

end Dif

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
