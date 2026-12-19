module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionOutput

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionCost
/-! Successful writer work in source-level units. This covers the fraction
tree, masks, and layer messages. The cursor, lookup draws, and terminal
bank are separate. A product includes one quartic multiplication in a
multiply-add, a square, or a Horner evaluation step. -/
open Finset
section

/-- k is the zero-based layer. Round k processes the duplicated bit. -/
def pairs (k i : ℕ) : ℕ := if i < k then 2^(k-(i+1)) else 0

theorem width {k i : ℕ} (lt : i < k) : 2 * pairs k i = 2^(k-i) := by
  rw [pairs,ite_eq_left lt,show k-i = k-(i+1)+1 by omega,pow_succ']

theorem pairsSum (k : ℕ) : ∑ i ∈ range (k+1), pairs k i = 2^k-1 := by
  induction k with
  | zero => simp [pairs]
  | succ k ih =>
    have step (j : ℕ) : pairs (k+1) (j+1) = pairs k j := by simp [pairs]
    rw [sum_range_succ',show pairs (k+1) 0 = 2^k by simp [pairs]]
    simp only [step,ih,pow_succ]
    have h : 0 < 2^k := by positivity
    omega

/-- The singleton weight list at k−1 is the initial list. Expansion
uses the previous suffix list once, with two writes per entry. -/
theorem suffixSum (k : ℕ) : ∑ i ∈ range k, pairs k (i+1) = 2^(k-1)-1 := by
  cases k with
  | zero => simp
  | succ k =>
    simpa [pairs] using pairsSum k

def sumBefore (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => sumBefore f n + f n

theorem sumBeforeRange (f : ℕ → ℕ) (n : ℕ) :
    sumBefore f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [sumBefore]
  | succ k ih => rw [sumBefore,sum_range_succ,ih]

theorem rowSum (n : ℕ) : sumBefore (fun k => 2^k) n = 2^n-1 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [sumBefore,ih,pow_succ]
    have h : 0 < 2^k := by positivity
    omega

def rounds (n : ℕ) := sumBefore (·+1) n
def tail (k i : ℕ) := 3*(k-i)
def tailReads (n : ℕ) := sumBefore (fun k => sumBefore (tail k) (k+1)) n
def suffixWork (n : ℕ) := sumBefore (fun k => 2^(k-1)-1) n
def interior (n : ℕ) := sumBefore (fun k => 2^k-1) (n-1)

theorem interiorCount (n : ℕ) : interior n + (n-1) = 2^(n-1)-1 := by
  have h (l : ℕ) : sumBefore (fun k => 2^k-1) l + l = sumBefore (fun k => 2^k) l := by
    induction l with
    | zero => rfl
    | succ k ih =>
      simp only [sumBefore]
      have h : 0 < 2^k := by positivity
      omega
  rw [interior,h,rowSum]

def rowProducts (leaf : Bool) : ℕ := if leaf then 8 else 15
def bindProducts (leaf : Bool) : ℕ := if leaf then 2 else 4
def layerProducts (b k : ℕ) (leaf : Bool) :=
  (2^(k-1)-1) + 3*b + (6*b+16)*(k+1) +
    b*(rowProducts leaf + bindProducts leaf)*(2^k-1)

def roundProducts (b k : ℕ) (leaf : Bool) (i : ℕ) :=
  6*b + 16 + b * (if i < k then (rowProducts leaf + bindProducts leaf)*pairs k i else 3)

theorem layerCount (b k : ℕ) (leaf : Bool) :
    layerProducts b k leaf =
      (∑ i ∈ range k, pairs k (i+1)) + ∑ i ∈ range (k+1), roundProducts b k leaf i := by
  have all := pairsSum k
  rw [sum_range_succ,show pairs k k = 0 by simp [pairs],add_zero] at all
  have step (i : ℕ) (hi : i ∈ range k) : roundProducts b k leaf i =
      6*b+16+b*((rowProducts leaf+bindProducts leaf)*pairs k i) := by
    rw [roundProducts,ite_eq_left (mem_range.mp hi)]
  rw [suffixSum,sum_range_succ,sum_congr rfl step,sum_add_distrib,← mul_sum,← mul_sum,
    all,sum_const,card_range,smul_eq_mul,roundProducts,ite_eq_right (lt_irrefl k),layerProducts]
  ring

/-- Two leaf nodes per bottom row, two general nodes per later row.
The root adds two general nodes, one fixed inverse, and one product. -/
def treeProducts (n b : ℕ) :=
  b * (2 * 2^(n-2) + 6 * (2^(n-2)-1) + (6+276+1))

def writerProducts (n b : ℕ) :=
  treeProducts n b + sumBefore (fun k => layerProducts b k false) (n-1)
    + layerProducts b (n-1) true

def claimProducts (n : ℕ) := 3*(rounds n + (rounds n - n))
def pads (n b : ℕ) := 7*b + n*(1+4*b) + 6*rounds n + tailReads n
def cells (n b : ℕ) := b*(2^n+4*(2^(n-1)-1))

/-- n ≥ 2 for both registered layouts. The payload counts 32 bytes per
quartic, excluding vector metadata, padding, capacity slack, and input. -/
structure Totals where
  binReads : ℕ
  treeBytes : ℕ
  internalPairs : ℕ
  leafPairs : ℕ
  suffixPairs : ℕ
  tailPads : ℕ
  padWords : ℕ
  products : ℕ
  scales : ℕ
  withClaims : ℕ
  deriving DecidableEq

def totals (n b : ℕ) : Totals :=
  ⟨b*2^n,cells n b*32,b*interior n,b*(2^(n-1)-1),suffixWork n,tailReads n,
    4*pads n b,writerProducts n b,2*rounds n,writerProducts n b+claimProducts n⟩

theorem rotation : totals 20 18 =
    ⟨18874368,1811937024,9436824,9437166,524268,3990,27344,311976426,420,311977626⟩ := by
  decide +kernel

theorem switching : totals 10 13 =
    ⟨13312,1276288,6526,6643,502,495,5784,226711,110,227011⟩ := by
  decide +kernel

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionCost
