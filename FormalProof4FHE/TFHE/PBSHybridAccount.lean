module
public import FormalProof4FHE.TFHE.PBSHybridMixed
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Hybrid
open Triple.Dormant
set_option exponentiation.threshold 8192
open Margin (Quote)

def setup : ℚ := 1/2^630 + (1/2^512 + 1/2^512)

def pair (c : ℚ) := 1/2^2075 + (1/2^2075 + (1/2^236 + c))
def single (c : ℚ) (w : ℕ) := 1/2^5516 + (1/2^896 + (1/2^w + c))

/-- A local estimate. The first exponent is used only at a gate that
reads two different previously computed wires. -/
def check {d : ℕ} (Q : Quote d) (w p q : ℕ) : Bool :=
  let u := 2*d-1
  Address.check u w && decide (42 ≤ d ∧ d ≤ width ∧
    (1/d:ℚ) + 1/width ≤ 2/u ∧ p ≤ q ∧
    setup + 2786^2 * pair Q.price ≤ 1/2^p ∧
    setup + 2786 * pair Q.price ≤ 1/2^q ∧
    setup + 2786 * single Q.price w ≤ 1/2^q)

structure Budget (d p q : ℕ) : Prop where
  low : 42 ≤ d
  finer : p ≤ q
  enough : ∀ (t : Twiddles) {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock)
    (os : List Op) (o : Op), initial + multiplier os o * average t d bits rows os o ≤
      if computed os o ∧ o.1 ≠ o.2 then 1/2^p else 1/2^q

theorem initial_eq : initial = (setup:ℝ) := by
  unfold initial setup
  push_cast
  rfl

theorem pair_bound (c : ℚ) (p : ℕ)
    (h : setup + 2786^2 * pair c ≤ 1/2^p) :
    initial + factor^2 * (1/2^2075 + (1/2^2075 + (1/2^236 + (c:ℝ)))) ≤ 1/2^p := by
  rw [initial_eq,factor]
  have he := (Rat.cast_le (K := ℝ)).mpr h
  unfold pair at he
  push_cast at he
  exact he
end Circuit.Hybrid
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
