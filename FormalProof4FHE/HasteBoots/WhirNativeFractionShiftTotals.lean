module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionResponses

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionShiftTotals
open WhirGoldFour (K)
open WhirSharedSumcheck (Shift)
open WhirBooleanRows (table)
open Finset
noncomputable section

variable (c : Shift) (g : K)

def weight (m j : ℕ) := c.base.weight j + ∑ i ∈ range m, if h : i < c.count then
  g^(i+1) * c.weights ⟨i,h⟩ j else 0

def claim (m : ℕ) := c.base.sigma + ∑ i ∈ range m, if h : i < c.count then
  g^(i+1) * c.value ⟨i,h⟩ else 0

theorem weightZero : weight c g 0 = c.base.weight := by funext j; simp [weight]
theorem claimZero : claim c g 0 = c.base.sigma := by simp [claim]

theorem weightStep {i : ℕ} (lt : i < c.count) :
    weight c g (i+1) = fun j => weight c g i j +
      g^(i+1) * table (c.point ⟨i,lt⟩) c.vars j := by
  funext j
  rw [weight,sum_range_succ,dite_eq_left lt,← add_assoc]
  rfl

theorem claimStep {i : ℕ} (lt : i < c.count) :
    claim c g (i+1) = g^(i+1) * c.value ⟨i,lt⟩ + claim c g i := by
  rw [claim,sum_range_succ,dite_eq_left lt,← add_assoc,add_comm]
  rfl

theorem weightEnd : weight c g c.count = (c.next g).weight := by
  funext j
  rw [Shift.next]
  simp only [sum_fin_eq_sum_range,weight]

theorem claimEnd : claim c g c.count = (c.next g).sigma := by
  rw [Shift.next]
  simp only [sum_fin_eq_sum_range,claim]

/-- Count the Rust arithmetic helpers. Field scales each perform four
base multiplications. A domain read does exactly 32 squarings and at
most one additional multiplication per index bit. -/
structure Fee where
  products : ℕ
  scales : ℕ
  differences : ℕ
  additions : ℕ
  symbols : ℕ
  domainSquares : ℕ
  domainProductsBound : ℕ
  deriving DecidableEq

def Fee.join (a b : Fee) : Fee :=
  ⟨a.products+b.products,a.scales+b.scales,a.differences+b.differences,a.additions+b.additions,
    a.symbols+b.symbols,a.domainSquares+b.domainSquares,a.domainProductsBound+b.domainProductsBound⟩

def first (n d : ℕ) : Fee := ⟨(n-1)+(d-1)+1,0,n-1,n,0,0,0⟩
def samples (n d b t : ℕ) : Fee :=
  ⟨t*((d-1)+2),t*(n-1),t*(n-1),t*n,t,t*32,t*b⟩

def total (n d b t : ℕ) : Fee := (first n d).join (samples n d b t)

theorem samplesMore (n d b t : ℕ) :
    (samples n d b 1).join (samples n d b t) = samples n d b (t+1) := by
  simp only [samples,Fee.join,Nat.add_mul,one_mul,Nat.add_comm]

theorem schedules :
    total 8192 13 15 106 = ⟨9688,868246,876437,876544,106,3392,1590⟩ ∧
    total 1024 10 13 78 = ⟨1891,79794,80817,80896,78,2496,1014⟩ ∧
    total 128 7 12 47 = ⟨510,5969,6096,6144,47,1504,564⟩ := by decide

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionShiftTotals
