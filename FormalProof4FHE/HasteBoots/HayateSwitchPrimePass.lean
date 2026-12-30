module
public import FormalProof4FHE.HasteBoots.HayateSwitchPrimeSlice

@[expose] public section
/-! In-place stage invariant. The source loops overwrite two
disjoint prefixes. The mathematical target supplies one equation for
each pair and is unconstrained by a particular visit order. -/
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

/-- Parameters of a single stage in a possibly offset subtransform. -/
structure Pass where
  cap : ℕ
  b : ℕ
  n : ℕ
  count : ℕ
  start : ℕ
  t : ℕ
  m : ℕ
  w : Row
  x : Row
  y : Row

namespace Pass
variable (q : Pass)

def pos (j : ℕ) := q.b+2*q.t*j
def factor (j : ℕ) := q.w (q.start+j)

def pairAt (b k : ℕ) (w : Word) : Prop :=
  let v := NativeGoldSolinas.mul (q.x (b+q.t+k)) w
  q.y (b+k) = NativeGoldSolinas.add (q.x (b+k)) v ∧
  q.y (b+q.t+k) = NativeGoldSolinas.sub (q.x (b+k)) v

structure Valid : Prop where
  full : q.cap % 8 = 0
  aligned : q.b % 8 = 0
  end_le : q.b+q.n ≤ q.cap
  small : q.cap < 2^64
  width : 0 < q.t
  groups : 0 < q.m
  size : 2*q.t*q.m = q.n
  twiddles : q.start+q.m ≤ q.count
  unchanged : outside q.x q.y q.b q.n
  pairs : ∀ j, j < q.m → ∀ k, k < q.t → q.pairAt (q.pos j) k (q.factor j)

/-- Everything strictly before the active group and the two prefixes
of the active halves have been written. The prefixes may differ while
the two stores of a single butterfly are in progress. -/
def cursor (p u v : ℕ) : Row := fun i =>
  if q.b ≤ i ∧ (i < p+u ∨ (p+q.t ≤ i ∧ i < p+q.t+v)) then q.y i else q.x i

def upto (p : ℕ) : Row := fun i => if q.b ≤ i ∧ i < p then q.y i else q.x i

theorem upto_begin : q.upto q.b = q.x := by
  funext i
  exact ite_eq_right (by omega : ¬(q.b ≤ i ∧ i < q.b))

theorem upto_end (ok : q.Valid) : q.upto (q.b+q.n) = q.y := by
  funext i
  unfold upto
  split
  · rfl
  · exact ok.unchanged i (by omega)

theorem zero (p : ℕ) : q.cursor p 0 0 = q.upto p := by
  funext i
  unfold cursor upto
  split_ifs <;> first | rfl | omega

theorem next (j : ℕ) : q.cursor (q.pos j) q.t q.t = q.upto (q.pos (j+1)) := by
  funext i
  rw [show q.pos (j+1) = q.pos j + 2*q.t by unfold pos; rw [Nat.mul_succ]; omega]
  unfold cursor upto
  split_ifs <;> first | rfl | omega

theorem final_pos (ok : q.Valid) : q.pos q.m = q.b+q.n := by rw [pos,ok.size]

theorem fits (ok : q.Valid) {j : ℕ} (lt : j < q.m) :
    q.b ≤ q.pos j ∧ q.pos j+2*q.t ≤ q.cap := by
  have h := Nat.mul_le_mul_left (2*q.t) (Nat.succ_le_of_lt lt)
  rw [Nat.mul_succ,ok.size] at h
  unfold pos
  have := ok.end_le
  omega

theorem upto_read {p i : ℕ} (h : p ≤ i) : q.upto p i = q.x i := by
  unfold upto
  split <;> first | rfl | omega

theorem upto_write {p i : ℕ} (lo : q.b ≤ i) (hi : i < p) :
    q.upto p i = q.y i := by simp [upto,lo,hi]

theorem upto_step (p d : ℕ) : outside (q.upto p) (q.upto (p+d)) p d := by
  intro i hi
  unfold upto
  split_ifs <;> first | rfl | omega

variable {p k d : ℕ}

theorem read_left (hi : k+d ≤ q.t) (i : ℕ) (lo : p+k ≤ i) (lt : i < p+k+d) :
    q.cursor p k k i = q.x i := by
  unfold cursor
  split <;> first | rfl | omega

theorem read_right (i : ℕ) (lo : p+q.t+k ≤ i) :
    q.cursor p k k i = q.x i := by
  unfold cursor
  split <;> first | rfl | omega

theorem write_left (first : q.b ≤ p) (i : ℕ) (lo : p+k ≤ i) (lt : i < p+k+d) :
    q.cursor p (k+d) k i = q.y i := by
  unfold cursor
  split <;> first | rfl | omega

theorem write_right (first : q.b ≤ p) (i : ℕ) (lo : p+q.t+k ≤ i) (lt : i < p+q.t+k+d) :
    q.cursor p (k+d) (k+d) i = q.y i := by
  unfold cursor
  split <;> first | rfl | omega

theorem step_left (p k d : ℕ) :
    outside (q.cursor p k k) (q.cursor p (k+d) k) (p+k) d := by
  intro i hi
  unfold cursor
  split_ifs <;> first | rfl | omega

theorem step_right (p k d : ℕ) :
    outside (q.cursor p (k+d) k) (q.cursor p (k+d) (k+d)) (p+q.t+k) d := by
  intro i hi
  unfold cursor
  split_ifs <;> first | rfl | omega

end Pass

end Prime
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
