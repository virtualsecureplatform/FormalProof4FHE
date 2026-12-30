module
public import FormalProof4FHE.HasteBoots.HayateSwitchPrimePass

@[expose] public section
/-! The two final stages process adjacent groups together.
Prove that permuting the twiddles and interleaving twice implements
four ordinary butterflies in exactly their scalar memory order. -/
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

namespace Tail
open Gather

def stride (last : Bool) : ℕ := if last then 4 else 2
def half (last : Bool) : ℕ := if last then 1 else 2
def pick (last : Bool) : Pack → Pack → Pack := if last then left1 else left2
def other (last : Bool) : Pack → Pack → Pack := if last then right1 else right2

variable (q : Pass) (last : Bool) (i : ℕ)

def at8 := q.b+8*i
def atW := q.start+(stride last*i)
def w : Pack :=
  if last then swap12 (chunk q.w (atW q last i))
  else four (q.w (atW q last i)) (q.w (atW q last i))
    (q.w (atW q last i+1)) (q.w (atW q last i+1))

def first := chunk q.x (at8 q i)
def second := chunk q.x (at8 q i+4)
def x := pick last (first q i) (second q i)
def y := other last (first q i) (second q i)
def prod := mul (y q last i) (w q last i)
def plus := add (x q last i) (prod q last i)
def minus := sub (x q last i) (prod q last i)
def output := two (packed (pick last (plus q last i) (minus q last i)))
    (packed (other last (plus q last i) (minus q last i)))

structure Valid : Prop extends q.Valid where
  tiny : q.t = half last
  groups8 : q.n % 8 = 0

theorem enough (h : Valid q last) :
    q.n/8*stride last = q.m := by
  have n := h.groups8
  have e := h.size
  rw [h.tiny] at e
  cases last <;> norm_num [half,stride] at * <;> omega

theorem lane_pair (h : Valid q last) (hi : i < q.n/8) {u k : ℕ}
    (hu : u < stride last) (hk : k < half last) :
    let p := at8 q i+(2*half last*u)
    let v := NativeGoldSolinas.mul (q.x (p+half last+k)) (q.w (atW q last i+u))
    q.y (p+k) = NativeGoldSolinas.add (q.x (p+k)) v ∧
    q.y (p+half last+k) = NativeGoldSolinas.sub (q.x (p+k)) v := by
  have bound := Nat.mul_le_mul_left (stride last) (Nat.succ_le_of_lt hi)
  rw [Nat.mul_succ,Nat.mul_comm _ (q.n/8),enough q last h] at bound
  have z := h.pairs (stride last*i+u) (by omega) k (by rw [h.tiny]; exact hk)
  unfold Pass.pairAt Pass.pos Pass.factor at z
  rw [h.tiny,Nat.mul_add,← Nat.mul_assoc,
    show 2*half last*stride last = 8 by cases last <;> rfl,
    ← Nat.add_assoc,← Nat.add_assoc] at z
  exact z

theorem two_output (h : Valid q false) (hi : i < q.n/8) :
    output q false i = octet q.y (at8 q i) := by
  have h0 := lane_pair q false i h hi (u := 0) (k := 0) (by decide) (by decide)
  have h1 := lane_pair q false i h hi (u := 0) (k := 1) (by decide) (by decide)
  have h2 := lane_pair q false i h hi (u := 1) (k := 0) (by decide) (by decide)
  have h3 := lane_pair q false i h hi (u := 1) (k := 1) (by decide) (by decide)
  unfold output octet
  refine congrArg₂ two (congrArg packed ?_) (congrArg packed ?_)
  all_goals funext j; fin_cases j
  · exact h0.1.symm
  · exact h1.1.symm
  · exact h0.2.symm
  · exact h1.2.symm
  · exact h2.1.symm
  · exact h3.1.symm
  · exact h2.2.symm
  · exact h3.2.symm

theorem one_output (h : Valid q true) (hi : i < q.n/8) :
    output q true i = octet q.y (at8 q i) := by
  have h0 := lane_pair q true i h hi (u := 0) (k := 0) (by decide) (by decide)
  have h1 := lane_pair q true i h hi (u := 1) (k := 0) (by decide) (by decide)
  have h2 := lane_pair q true i h hi (u := 2) (k := 0) (by decide) (by decide)
  have h3 := lane_pair q true i h hi (u := 3) (k := 0) (by decide) (by decide)
  unfold output octet
  refine congrArg₂ two (congrArg packed ?_) (congrArg packed ?_)
  all_goals funext j; fin_cases j
  · exact h0.1.symm
  · exact h0.2.symm
  · exact h1.1.symm
  · exact h1.2.symm
  · exact h2.1.symm
  · exact h2.2.symm
  · exact h3.1.symm
  · exact h3.2.symm

theorem output_eq (h : Valid q last) (hi : i < q.n/8) :
    output q last i = octet q.y (at8 q i) := by
  cases last
  · exact two_output q i h hi
  · exact one_output q i h hi

end Tail

end Prime
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
