module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionWeights

@[expose] public section
/-! A quadratic is represented by its two Boolean evaluations and its
leading coefficient. The same weights apply to numerators and denominators. -/
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionSamples
open WhirGoldFour (K)
open WhirGateCubic (Vec cut)
open WhirGateSteps (Msg horner)
open WhirLookupRegistration (Setup)
open WhirTopFraction (Row)
open WhirGkrRewind (Level node halves)
open WhirNativeFractionTree (Copies)
open WhirNativeFractionPoints (active suffix interpolate)
open WhirNativeFractionWeights (weight factor)
open Finset
noncomputable section

abbrev Triple := Fin 3 → K
abbrev Samples := Fin 3 → Fin 2 → K

def eval (q : Triple) (x : K) := q 0 + x*(q 1-q 0-q 2+x*q 2)

def sample (a b : Msg) : Samples := ![node a,node b,node (b-a)]
def repeated (a : Msg) : Samples := ![node a,node a,0]

theorem interpolation (a b : Msg) (l : Fin 2) (x : K) :
    eval (fun j => sample a b j l) x = node (interpolate a b x) l := by
  change node a l + x*(node b l - node a l - node (b-a) l + x*node (b-a) l) = _
  fin_cases l <;> simp [node,interpolate] <;> ring

theorem constant (a : Msg) (l : Fin 2) (x : K) :
    eval (fun j => repeated a j l) x = node a l := by
  change node a l + x*(node a l - node a l - 0 + x*0) = _
  ring

theorem sumEval {I : Type} (u : Finset I) (v : I → Triple) (x : K) :
    eval (fun j => ∑ a ∈ u, v a j) x = ∑ a ∈ u, eval (v a) x := by
  simp only [eval,← mul_sum,sum_sub_distrib,sum_add_distrib]

theorem scaleEval (v : Triple) (a x : K) :
    eval (fun j => a*v j) x = a*eval v x := by rw [eval,eval]; ring

variable {k : ℕ} {s : Setup} (r z : Vec (k+1)) (t : Level s (k+1+1))
  (i : Fin (k+1)) (u : Row s)

def pair (j : ℕ) := sample (active z t u i.val (2*j)) (active z t u i.val (2*j+1))

def tally (n : ℕ) : Samples :=
  fun a l => ∑ j ∈ range n, weight r (i.val+1) k j * pair z t i u j a l

def summary : Samples :=
  if i.val < k then tally r z t i u (2^(k-(i.val+1)))
  else repeated (active z t u i.val 0)

theorem tallyValue (n : ℕ) (l : Fin 2) (x : K) :
    eval (fun j => tally r z t i u n j l) x =
      ∑ j ∈ range n, weight r (i.val+1) k j * node (halves t u (cut z i (suffix i j) x)) l := by
  unfold tally
  rw [sumEval (range n) (fun j a => weight r (i.val+1) k j * pair z t i u j a l)]
  apply sum_congr rfl
  intro j _
  rw [scaleEval (fun a => pair z t i u j a l),WhirNativeFractionPoints.interp]
  exact congrArg (_ * ·) (interpolation _ _ _ _)

theorem summaryValue (copies : Copies t) (l : Fin 2) (x : K) :
    eval (fun j => summary r z t i u j l) x =
      ∑ j ∈ range (2^((k+1)-(i.val+1))),
        weight r (i.val+1) (k+1) j * node (halves t u (cut z i (suffix i j) x)) l := by
  unfold summary
  by_cases h : i.val < k
  · have size : 2^((k+1)-(i.val+1)) = 2^(k-(i.val+1))+2^(k-(i.val+1)) := by
      rw [show (k+1)-(i.val+1) = k-(i.val+1)+1 by omega,pow_succ,mul_two]
    rw [ite_eq_left h,tallyValue,size,sum_range_add,← sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    rw [WhirNativeFractionPoints.duplicate z t copies,← add_mul,
      WhirNativeFractionWeights.copies r _ _ h (mem_range.mp hj)]
  · have last : i.val = k := by omega
    rw [ite_eq_right h,constant,show k+1-(i.val+1) = 0 by omega,pow_zero,sum_range_one,
      WhirNativeFractionPoints.topBit z t copies _ _ last,
      WhirNativeFractionWeights.empty _ _ _ _ (by omega),one_mul]

def batch (alpha : K) (v : Row s → Samples) : Triple :=
  fun j => ∑ a, (alpha^(2*a.val) * v a j 0 + alpha^(2*a.val+1) * v a j 1)

theorem batchValue (alpha : K) (v : Row s → Samples) (x : K) :
    eval (batch alpha v) x =
      ∑ a, (alpha^(2*a.val) * eval (fun j => v a j 0) x +
        alpha^(2*a.val+1) * eval (fun j => v a j 1) x) := by
  unfold batch
  rw [sumEval univ (fun (a : Row s) j => alpha^(2*a.val)*v a j 0 + alpha^(2*a.val+1)*v a j 1)]
  apply sum_congr rfl
  intro a _
  rw [eval,eval,eval]
  ring

def cubic (prefixEq y : K) (v : Triple) : Msg :=
  let right := prefixEq*y
  let left := prefixEq-right
  let slope := right-left
  let b := v 1 - v 0 - v 2
  ![left*v 0,left*b+slope*v 0,left*v 2+slope*b,slope*v 2]

theorem cubicValue (prefixEq y : K) (v : Triple) (x : K) :
    horner (cubic prefixEq y v) x = prefixEq * factor y x * eval v x := by
  simp [cubic,horner,eval,factor]
  ring

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionSamples
