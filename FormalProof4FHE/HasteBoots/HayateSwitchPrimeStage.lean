module
public import FormalProof4FHE.HasteBoots.HayateSwitchPrimeStore

@[expose] public section
/-! A complete source stage from the sliced twiddle table
through exhaustion of the outer iterator. The cost counts actual
block transitions in each body. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

variable {X : Type}

namespace Prime
open NativeFields (goldilocksModulus)
open NativeFieldRepresentation (GoldWord)
open NativeGoldSolinas (Word)
open Source.Code (Entry Path Total)

namespace Loop
variable (l : Loop) (q : Pass) (j i : ℕ)

def cost := 2+l.loc 0 0 2 2+1+1+1+l.loc 1 1 3 3
def groupCost := 2+1+l.loc 3 3 7 7+l.count q*l.cost+3
def duration := 4+q.m*l.groupCost q+2

theorem step (h : l.Valid q) (hj : j < q.m) (hi : i < l.count q) :
    l.Step (l.head q j i) l.cost (l.head q j (i+1)) := by
  have b := l.bounds q j i h hj hi
  exact (((((l.choose q j i hi).trans (l.load q j i b)).trans (l.multiply q j i b)).trans
    (l.plus q j i h hj hi)).trans (l.minus q j i h hj hi)).trans (l.publish q j i b)

theorem walk (h : l.Valid q) (hj : j < q.m) (hi : i ≤ l.count q) :
    l.Step (l.head q j 0) (i*l.cost) (l.head q j i) := by
  induction i with
  | zero =>
    rw [Nat.zero_mul]
    intro bank
    cases l <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  | succ i ih =>
    rw [Nat.succ_mul]
    exact (ih (by omega)).trans (l.step q j i h hj hi)

theorem group (h : l.Valid q) (hj : j < q.m) :
    l.Step (l.outer q j) (l.groupCost q) (l.outer q (j+1)) :=
  ((((l.take_group q j hj).trans (l.split_at q j)).trans (l.enter q j)).trans
    (l.walk q j _ h hj le_rfl)).trans (l.leave q j h)

theorem visit (h : l.Valid q) (hj : j ≤ q.m) :
    l.Step (l.outer q 0) (j*l.groupCost q) (l.outer q j) := by
  induction j with
  | zero =>
    rw [Nat.zero_mul]
    intro bank
    cases l <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  | succ j ih =>
    rw [Nat.succ_mul]
    exact (ih (by omega)).trans (l.group q j h hj)

theorem whole (h : l.Valid q) :
    l.Step (l.beginAt q) (l.duration q) (l.endAt q) :=
  ((l.chunk_zip q h).trans (l.visit q _ h le_rfl)).trans (l.exhausted q h)

end Loop

end Prime
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
