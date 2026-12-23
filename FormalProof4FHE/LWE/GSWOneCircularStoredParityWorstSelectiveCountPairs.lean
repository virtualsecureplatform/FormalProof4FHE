import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountDisplace

/-! # Full support reads on distinct quadratic pairs -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent Tangent.Clique.Direct.Reorder.Block.Fixed
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Restriction
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public.Rows.Projection (depth)
open Fragile (grid prime removed pairs mass altered)
open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)

variable (k : ℕ) (f : Guess k)
local notation "N" => dimension k
local notation "M" => count k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "key" => fixedRealView (p := publicSamples k) (native k) (fresh k)
variable (i : Fin (Fragile.prime k ^ 2)) (s : Secret k) (l : Reads k) (r : TraceMap k)



def skipsHit (X : Batch k) : Prop :=
  (∃ a, s a = true) ∧ f (save X) = s ∧ skips k i s (r X)

set_option maxHeartbeats 600000 in
theorem line_bound (hr : traces k f r) :
    (expectation (key s) fun X ↦ if skipsHit k f i s r X then (1:ℝ) else 0) ≤
    (expectation (key s) fun X ↦ if Fragile.near k f 0 s X then (1:ℝ) else 0) := by
  let obs := fun X : Batch k ↦ (r X,f (save X))
  let E := fun t : Reads k × Secret k ↦ (∃ a, s a = true) ∧ t.2 = s ∧ skips k i s t.1
  let _ : DecidablePred E := fun a ↦ Classical.propDecidable (E a)
  let Y := fun X : Batch k ↦ X - removed k (grid k i) s
  refine le_trans (b := expectation (key s) (fun X ↦ @ite ℝ (E ((obs ∘ Y) X)) (Classical.propDecidable _) 1 0)) ?_ ?_
  · change (expectation (key s) (fun X ↦ @ite ℝ (E (obs X)) (Classical.propDecidable _) 1 0)) ≤ _
    rw [Disclosure.partition k obs _ E,Disclosure.partition k (obs ∘ Y) _ E]
    refine Finset.sum_le_sum fun t ht ↦ ?_
    rw [Finset.mem_filter] at ht
    obtain ⟨hs,_,he⟩ := ht.2
    have hu := displace_law k i s t.1 hs (fun X ↦ @ite ℝ (obs X = t) (Classical.propDecidable _) 1 0)
    refine le_trans ?_ hu.le
    apply Span.mono_E
    intro X
    split
    next hx =>
      have hl : r X = t.1 := congrArg Prod.fst hx
      obtain ⟨ha,hb⟩ := hr X (X.1 + displacement k i s t.1) (by
        intro a j hj
        rw [hl] at hj
        simp [displacement_hidden k i s t.1 he a j hj])
      have ht' : obs (X.1 + displacement k i s t.1,X.2) = t :=
        (Prod.ext ha hb : _ = obs X).trans hx
      rw [ite_eq_left ht']
    split <;> norm_num
  apply Span.mono_E
  intro X
  split
  next h =>
    have hz : Fragile.near k f 0 s X := by
      refine ⟨i,?_⟩
      have he : f (save (X - removed k (grid k i) s)) = s := h.2.1
      simp [altered,readView_storeTranscript,he,Fragile.distance]
    rw [ite_eq_left hz]
  split <;> norm_num

def few (X : Batch k) : Prop :=
  (∃ a, s a = true) ∧ f (save X) = s ∧
    (pairs k (completeCols k s (r X))).card ≤ scale k ^ 6

theorem few_bound (hr : traces k f r) :
    Fragile.mass k (fun t ↦ few k f t r) ≤
    ((Fragile.prime k ^ 2 : ℕ) : ℝ) * Fragile.mass k (Fragile.near k f 0) := by
  refine (Fragile.union_bound k _ (fun j t ↦ skipsHit k f j t r) ?_).trans ?_
  · rintro t X _ ⟨hs,hf,he⟩
    obtain ⟨j,hj⟩ := Fragile.missed k _ he
    exact ⟨j,hs,hf,hj⟩
  calc
    _ ≤ ∑ _ : Fin (Fragile.prime k ^ 2), Fragile.mass k (Fragile.near k f 0) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      exact Finset.expect_le_expect fun t _ ↦ line_bound k f j t r hr
    _ = _ := by simp

theorem few_secure (hl : Hard depth) (B : Polynomial ℕ)
    (F : ∀ j, Guess j) (hf : ∀ j, Fits j (F j) (B.eval j))
    (g : ∀ j, TraceMap j) (hr : ∀ j, traces j (F j) (g j)) :
    negligible (fun j ↦ ENNReal.ofReal (Fragile.mass j (fun t ↦ few j (F j) t (g j)))) := by
  refine negligible_of_le ?_ (scaled ((2 * (Polynomial.X+1)^3)^2) (Fragile.near_secure hl B F hf 0))
  intro j
  apply ENNReal.ofReal_le_ofReal
  refine (few_bound j (F j) (g j) (hr j)).trans (mul_le_mul_of_nonneg_right ?_ ?_)
  · simp only [Polynomial.eval_pow,Polynomial.eval_mul,Polynomial.eval_ofNat,
      Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one]
    exact Nat.cast_le.mpr (Fragile.prime_bounds j).2
  apply Finset.expect_nonneg
  intro t _
  exact nonneg_mean _ fun _ ↦ by split <;> norm_num


def lowCoverage (X : Batch k) : Prop :=
  f (save X) = s ∧ (pairs k (completeCols k s (r X))).card ≤ scale k ^ 6

theorem low_secure (hl : Hard depth) (B : Polynomial ℕ)
    (F : ∀ j, Guess j) (hf : ∀ j, Fits j (F j) (B.eval j))
    (g : ∀ j, TraceMap j) (hr : ∀ j, traces j (F j) (g j)) :
    negligible (fun j ↦ ENNReal.ofReal (Fragile.mass j (fun t ↦ lowCoverage j (F j) t (g j)))) := by
  let zero : ∀ j, Guess j := fun _ _ _ ↦ false
  have hz := Fragile.near_secure hl 0 zero (by
    intro j a
    rw [Polynomial.eval_zero]
    exact .constant _ _) 0
  refine negligible_of_le ?_ (negligible_ofReal_add (few_secure hl B F hf g hr) hz)
  intro j
  apply ENNReal.ofReal_le_ofReal
  unfold Fragile.mass
  rw [← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro t _
  rw [← expectation_add]
  apply Span.mono_E
  intro X
  by_cases h : lowCoverage j (F j) t (g j) X
  · rw [ite_eq_left h]
    by_cases ht : ∃ a, t a = true
    · rw [ite_eq_left (show few j (F j) t (g j) X from ⟨ht,h⟩)]
      split <;> norm_num
    have he : t = fun _ ↦ false := funext fun a ↦
      Bool.eq_false_iff.mpr (fun hh ↦ ht ⟨a,hh⟩)
    have hn : Fragile.near j (zero j) 0 t X := by
      refine ⟨⟨0,(Nat.zero_le _).trans_lt (Fragile.prime_bounds j).1⟩,?_⟩
      simp [Fragile.distance,zero,he]
    rw [ite_eq_left hn]
    split <;> norm_num
  rw [ite_eq_right h]
  split_ifs <;> norm_num

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
