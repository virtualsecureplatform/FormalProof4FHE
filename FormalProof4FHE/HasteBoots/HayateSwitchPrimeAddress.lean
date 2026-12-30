module
public import FormalProof4FHE.HasteBoots.HayateSwitchPrimeLanes

@[expose] public section
/-! Bounds and noninterference for every paired load and store,
including an unrolled group of four and the single-word fallback. -/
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

def indices (k : ℕ) := if l.width = 1 then [k] else lane k

structure Bounds : Prop where
  full : q.cap%8 = 0
  first : q.b ≤ q.pos j
  inside : l.ix i+l.width ≤ q.t
  stop : q.pos j+2*q.t ≤ q.cap
  left : l.low q j i % l.width = 0
  right : l.high q j i % l.width = 0

theorem bounds (h : l.Valid q) (hj : j < q.m) (hi : i < l.count q) : l.Bounds q j i := by
  obtain ⟨first,stop⟩ := q.fits h.toValid hj
  have hi' := Nat.mul_le_mul_left l.width (Nat.succ_le_of_lt hi)
  rw [Nat.mul_succ,show l.width*l.count q = q.t from l.lane_count q h] at hi'
  have rem : q.pos j%l.width = 0 := by
    have a := h.aligned
    have c := h.divisible
    unfold Pass.pos
    rw [Nat.add_mod,Nat.mul_mod (2*q.t),Nat.mul_mod 2,c]
    have ea : q.b%l.width = 0 := by
      have : l.width = 1 ∨ l.width = 4 := by cases l <;> first | exact Or.inl rfl | exact Or.inr rfl
      rcases this with z|z <;> rw [z] <;> omega
    simp [ea]
  refine ⟨h.full,first,hi',stop,?_,?_⟩
  · rw [low,ix,Nat.add_mod,rem]
    simp
  · rw [high,ix,Nat.add_mod,Nat.add_mod (q.pos j),rem,h.divisible]
    simp

theorem fetch (a : Row) (k : ℕ) (full : q.cap%8 = 0)
    (align : k%l.width = 0) (stop : k+l.width ≤ q.cap) :
    (l.mem q.cap a).select (l.indices k) = l.read a k := by
  cases l <;> first
    | exact read1 (show k < q.cap from stop)
    | exact read4 align full stop

theorem store (a b : Row) (k : ℕ) (full : q.cap%8 = 0)
    (align : k%l.width = 0) (stop : k+l.width ≤ q.cap)
    (eq : outside a b k l.width) :
    (l.mem q.cap a).replace (l.indices k) (l.read b k) = l.mem q.cap b := by
  cases l <;> first
    | exact store1 (show k < q.cap from stop) eq
    | exact store4 align full stop eq

theorem read_eq (a b : Row) (k : ℕ)
    (eq : ∀ d, k ≤ d → d < k+l.width → a d = b d) : l.read a k = l.read b k := by
  cases l <;> first
    | exact congrArg Scalar.item (eq k le_rfl (Nat.lt_succ_self k))
    | exact congrArg Prime.packed (chunk_eq eq)

theorem read_low (h : l.Bounds q j i) :
    (l.mem q.cap (l.current q j i)).select (l.indices (l.low q j i)) = l.read q.x (l.low q j i) := by
  have := h.inside
  have := h.stop
  rw [l.fetch q _ _ h.full h.left (by unfold low; omega)]
  exact l.read_eq _ _ _ (q.read_left h.inside)

theorem read_high (h : l.Bounds q j i) :
    (l.mem q.cap (l.current q j i)).select (l.indices (l.high q j i)) = l.read q.x (l.high q j i) := by
  have := h.inside
  have := h.stop
  rw [l.fetch q _ _ h.full h.right (by unfold high; omega)]
  exact l.read_eq _ _ _ (fun k hk _ => q.read_right k hk)

theorem write_low (h : l.Bounds q j i) :
    (l.mem q.cap (l.current q j i)).replace (l.indices (l.low q j i))
      (l.read q.y (l.low q j i)) = l.mem q.cap (l.pending q j i) := by
  have := h.inside
  have := h.stop
  rw [← l.read_eq (l.pending q j i) q.y (l.low q j i) (q.write_left h.first)]
  exact l.store q _ _ _ h.full h.left (by unfold low; omega) (q.step_left _ _ _)

theorem write_high (h : l.Bounds q j i) :
    (l.mem q.cap (l.pending q j i)).replace (l.indices (l.high q j i))
      (l.read q.y (l.high q j i)) = l.mem q.cap (l.current q j (i+1)) := by
  have := h.inside
  have := h.stop
  have eq : l.ix (i+1) = l.ix i+l.width := Nat.mul_succ _ _
  rw [current,eq,← l.read_eq (q.cursor (q.pos j) (l.ix i+l.width) (l.ix i+l.width)) q.y (l.high q j i)
      (q.write_right h.first)]
  exact l.store q _ _ _ h.full h.right (by unfold high; omega) (q.step_right _ _ _)

end Loop

end Prime
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
