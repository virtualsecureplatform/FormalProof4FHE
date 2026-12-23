import FormalProof4FHE.LWE.GSWOneCircularShuffleFamily

/-! # Running the whole signed grid on a triangle observer -/

open OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Internal.Shuffle
open Interaction Extrapolate Sides Recycle GSWSelfKey

variable {q d b m : ℕ} [NeZero q] (e : Layouts d b m)
  (a : ℕ) (χ : ProbComp (ZMod q))
  (K : BatchTranscript (ZMod q) d (d.choose 2) → ProbComp Bool) (r : ℕ)

local notation "Raw" => BatchTranscript (ZMod q) d (d.choose 2)
local notation "Rows" => Groups (d.choose 2)

def keep (R : Rows) := Half.fixed a K (Half.marked Rᶜ)

def input (R : Rows) : ProbComp Raw := do
  let X ← Triangle.source a χ d
  let z ← $ᵗ Vec q (d.choose 2)
  return (X.1, X.2 + Half.noise a (erased R) z)

theorem value_delta (R : Rows) :
    Color.value a χ K R = delta (input a χ R) ($ᵗ Raw) K := by
  simp only [input, delta, score, bind_assoc, pure_bind, Color.value, Half.signed]
  rfl

theorem intersect (R T : Rows) :
    Color.value a χ (keep a K T) R = Color.value a χ K (R ∩ T) := by
  have h : Half.flags ∅ Tᶜ (erased R) = erased (R ∩ T) := by
    funext i
    by_cases hi : i ∈ T <;> simp [Half.flags, erased, hi]
  have he := evalDist_bind_congr' (Triangle.source a χ d) (Half.combined a K Tᶜ (erased R))
  rw [h] at he
  change Half.signed a χ (Half.fixed a K (Half.marked Tᶜ)) (erased R) =
    Half.signed a χ K (erased (R ∩ T))
  unfold Half.signed
  rw [probOutput_congr rfl he, probOutput_congr rfl (Half.uniform_fixed a K (Half.marked Tᶜ))]

def masks (S T : Groups b) := retain (side e 0) (side e 1) S T

def point (i j : ℕ) : Raw → ProbComp Bool :=
  if hi : node 1 r i ≤ b then
    if hj : node 1 r j ≤ b then
      uniformTest (fun S ↦ uniformTest (fun T ↦ keep a K (masks e S T)) _ hj) _ hi
    else fun _ ↦ pure false
  else fun _ ↦ pure false

def sweep := runGrid r (point e a K r)

def next := draw e fun t ↦ sweep t a K r

theorem point_delta (hn : 1*r^2 ≤ b) (R : Rows)
    (i : ℕ) (hi : i ≤ 2*r) (j : ℕ) (hj : j ≤ 2*r) :
    delta (input a χ R) ($ᵗ Raw) (point e a K r i j) =
      layers 1 r (profile (side e 0) (side e 1) a χ (keep a K R)) i j := by
  have ok (v : ℕ) (hv : v ≤ 2*r) : node 1 r v ≤ b := by
    by_cases h : v = r
    · simp [h, node_center]
    exact (node_range hv h).2.trans hn
  rw [point, dite_eq_left (ok i hi), dite_eq_left (ok j hj), uniform_delta, layers]
  simp_rw [uniform_delta, ← value_delta, intersect]
  unfold profile
  simp only [intersect, masks, Finset.inter_comm R]

theorem sweep_delta (hn : 1*r^2 ≤ b) (R : Rows) :
    (factor r : ℝ)^2 * Color.value a χ (sweep e a K r) R =
      project e r (coeff (Color.value a χ (keep a K R))) := by
  rw [value_delta, sweep, runGrid, sq, mul_assoc, line_delta, ← line_mul]
  refine Eq.trans ?_ (Internal.survivors (side e 0) (side e 1) a χ (keep a K R) r hn)
  apply line_congr
  intro i hi
  rw [line_delta]
  exact line_congr r (point_delta e a χ K r hn R i hi)

theorem next_delta (hn : 1*r^2 ≤ b) (R : Rows) :
    (factor r : ℝ)^2 * Color.value a χ (next e a K r) R =
      remainder b m r (coeff (Color.value a χ (keep a K R))) := by
  rw [value_delta, next, Shuffle.delta_draw, remainder, avg, avg, ← mul_div_assoc, Finset.mul_sum]
  exact congrArg (· / _) (Finset.sum_congr rfl fun t _ ↦ by
    rw [← value_delta, sweep_delta t a χ K r hn])

end FormalProof4FHE.LWE.GSWOneCircular.Internal.Shuffle
