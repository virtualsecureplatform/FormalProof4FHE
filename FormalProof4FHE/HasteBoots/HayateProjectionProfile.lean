module
public import FormalProof4FHE.HasteBoots.HayateProjectedRows
public import FormalProof4FHE.HasteBoots.WhirParameters

@[expose] public section
/-!
# Integer certificates for the eight-row projection experiment

HayateDesignOrbit derives the list bound from higher-rank incidence counts.
Check the exponents in the dyadic majorant of Theorem 4.5 and the
one-stage budgets separately. No claim about a particular seed is made.
-/
namespace FormalProof4FHE.HasteBoots.HayateOrbit.Profile
open WhirParameters
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
set_option exponentiation.threshold 2048

def m (large : Bool) := if large then 18 else 11
def k (large : Bool) := 2 ^ m large
def n (large : Bool) := 4 * k large
def threshold (large : Bool) := if large then 354410 else 2777
def agreement (large : Bool) := if large then 431540 else 3379
def q := goldilocksPrime ^ 6

def logUpper (r : ℕ) := [0,0,256,406,512,595,662,719,768,812].getD r 0

/-- Spend at most 2^(-271) on each of the eight terms. For rank one
use choose(n,t) ≤ 2^n. For the rest round logs upwards in units of 1/256. -/
theorem exponents (large : Bool) :
    let N := n large
    let K := k large
    let t := threshold large
    2^63 ≤ goldilocksPrime ∧ N ∣ goldilocksPrime - 1 ∧ K < t ∧ t < N ∧
    N + t + 271 ≤ 63 * (t - K) ∧
    ∀ i : Fin 7, let r := i.val + 2
      r ^ 256 ≤ 2 ^ logUpper r ∧ (r + 1)^256 ≤ 2 ^ logUpper (r+1) ∧
      256 * (9*N + 1 + 271) + logUpper r * r * (K-r) + logUpper (r+1) * N ≤
        256 * 63 * (r * (t - K - (8-r))) := by
  cases large <;> decide +kernel

theorem geometry (large : Bool) :
    let N := n large
    let t := threshold large
    let A := agreement large
    A = t + (N-t+8)/9 ∧ t ≤ A ∧ A < N ∧
    goldilocksPrime * 8 / (goldilocksPrime - N + A) = 8 ∧
    (N - A + 3) * 2^268 ≤ q := by
  cases large <;> decide +kernel

def spots (large : Bool) (d : ℕ) :=
  (agreement large - 1)^d * 2^268 ≤ (n large)^d

def ood (large : Bool) (u : ℕ) :=
  let limit := (n large - agreement large + 1).choose 2
  let pairs := Nat.choose 8 2 * (1 + q + q^2 + q^3)
  let triples := (8*q).choose 3 * (1 + q + q^2)
  (pairs * limit + triples) * (m large)^u * 2^268 ≤ limit * q^u

theorem chooseThree (a : ℕ) : a.choose 3 = a * (a-1) / 2 * (a-2) / 3 := by
  have e := Nat.choose_succ_right_eq a 2
  rw [Nat.choose_two_right] at e
  rw [← e, Nat.mul_div_cancel _ (by decide : 0 < 3)]

/-- Six samples and 210 columns meet the individual bounds.
One fewer fails the corresponding sufficient inequality. -/
theorem cutoffs (large : Bool) :
    spots large 210 ∧ ¬ spots large 209 ∧ ood large 6 ∧ ¬ ood large 5 := by
  unfold spots ood
  simp only [chooseThree, Nat.choose_two_right]
  cases large <;> decide +kernel

end FormalProof4FHE.HasteBoots.HayateOrbit.Profile
