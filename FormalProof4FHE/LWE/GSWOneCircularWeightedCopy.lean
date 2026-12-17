import FormalProof4FHE.LWE.GSWOneCircularWeightedPairs

/-! # Matching versus independent secret bits in the weighted error -/

open Matrix OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Triangle.FreeMask.Extract.Copy
open GSWSelfKey Recycle Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Retain (Bits Layout hidden rekey translate driver)
open Extract.Internal (pad observer noisy)
open FormalProof4FHE.BlockBinary (matrixErrorSampler)

variable {q n d h l : ℕ} [NeZero q] (a : ℕ) (p : Fin l ⊕ Fin h ≃ Fin n)
  (χ : ProbComp (ZMod q)) (K : Test q n (n.choose 2))
local notation "Z" => matrixErrorSampler (n+n.choose 2) (n.choose 2) χ

def offset (t : Bits h) : Vec q (n+n.choose 2) :=
  fun i ↦ Sum.elim (fun _ ↦ 0) (signal a (pad p t)) (finSumFinEquiv.symm i)

omit [NeZero q] in
theorem offset_eq (t : Bits h) (E : Errors q n (n.choose 2)) :
    offset a p t ᵥ* E = Pairs.bottom a (pad p t) E := by
  funext j
  simp only [vecMul, dotProduct, Pairs.bottom]
  rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
  simp only [offset, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, zero_mul,
    Finset.sum_const_zero, zero_add]
  rfl

def independent (d : ℕ) := do
  let t ← $ᵗ Bits h
  let C ← $ᵗ Seed q n d
  let s ← $ᵗ Bits h
  let H ← $ᵗ Matrix (Fin d) (Index n) (ZMod q)
  let e ← ProbComp.sampleIID (n.choose 2) χ
  let E ← Z
  K (C * H + E, hash a C (pad p s) ᵥ* H + Pairs.bottom a (pad p t) E + e)

theorem independent_eq (d : ℕ) :
    independent a p χ K d =
    (($ᵗ Bits h) >>= fun t ↦
      LeftoverHash.hashed (rekey (d := d) a (pad p) (offset a p t)) >>=
        post χ Z (translate K (offset a p t))) := by
  simp only [independent, LeftoverHash.hashed, post, finish, rekey, translate, bind_assoc,
    pure_bind, sub_vecMul, vecMul_add, vecMul_vecMul, offset_eq]
  congr 1
  funext t
  congr 1
  funext C
  congr 1
  funext s
  congr 1
  funext H
  congr 1
  funext z
  congr 1
  funext E
  congr 2
  abel

theorem compression (d : ℕ) :
    (independent a p χ K d).boolDistAdvantage (blind Z K d) ≤
      loss q h d + LearningWithErrors.realAdvantage (binary d (n.choose 2) χ)
        (driver χ K d (offset a p)) := by
  rw [advantage_eq_boolDistAdvantage, independent_eq]
  unfold ProbComp.boolDistAdvantage
  rw [probOutput_congr rfl (Retain.real_law χ K d (offset a p)),
    probOutput_congr rfl (Retain.uniform_law χ K d (offset a p))]
  refine (abs_sub_le _ _ _).trans (add_le_add ?_ le_rfl)
  refine (abs_probOutput_toReal_sub_le_tvDist _ _).trans ?_
  apply tvDist_bind_left_le_const'
  intro u
  exact (tvDist_bind_right_le _ _ _).trans
    (Retain.extract a (pad p) (Internal.pad_injective p) (offset a p u))

noncomputable def remaining (d : ℕ) :=
  (noisy a p χ K d).boolDistAdvantage (independent a p χ K d)

private theorem chain (a b c d e : ℝ) :
    |(|a-e| - |b-c|)| ≤ |b-a| + (|c-d| + |d-e|) := by
  apply (abs_abs_sub_abs_le _ _).trans
  rw [show a-e-(b-c) = (a-b) + ((c-d)+(d-e)) by ring]
  exact (abs_add_le _ _).trans (add_le_add (le_of_eq (abs_sub_comm _ _)) (abs_add_le _ _))


theorem comparison [NeZero (n+n.choose 2)] (d : ℕ) :
    |LearningWithErrors.realAdvantage (Internal.source a p q χ) K - remaining a p χ K d| ≤
      rowCost χ (Internal.active (d := d) a p χ K) +
      ((loss q h d + LearningWithErrors.realAdvantage (binary d (n.choose 2) χ) (driver χ K d (offset a p))) +
        rowCost χ (inactive (d := d) K)) := by
  refine le_trans ?_ (add_le_add le_rfl (add_le_add (compression a p χ K d) le_rfl))
  unfold rowCost
  rw [← mask_cost, ← mask_cost, advantage_eq_boolDistAdvantage,
    advantage_eq_boolDistAdvantage, advantage_eq_boolDistAdvantage]
  unfold remaining ProbComp.boolDistAdvantage
  rw [probOutput_congr rfl (Internal.active_real (d := d) a p χ K),
    probOutput_congr rfl (Internal.active_uniform (d := d) a p χ K),
    probOutput_congr rfl (inactive_real (d := d) χ K),
    probOutput_congr rfl (inactive_uniform (d := d) χ K a)]
  exact chain _ _ _ _ _


attribute [local instance] Retain.full_ne

variable (O : ∀ k, ViewObserver k) (L : ∀ k, Layout k)

noncomputable def test (k : ℕ) :=
  driver (narrow k) (observer O L k) (size k) (offset (cutoff k) (L k))

noncomputable def target (k : ℕ) :=
  remaining (cutoff k) (L k) (narrow k) (observer O L k) (size k)

theorem circular_iff_independent
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroCost O k)))
    (hr : negligibleTest (fun k ↦ row (narrow k) (Internal.genuine O L k)))
    (hi : negligibleTest (fun k ↦ row (narrow k) (Internal.random O L k)))
    (ht : negligibleTest (test O L)) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (O k))) ↔
    negligible (fun k ↦ ENNReal.ofReal (target O L k)) := by
  rw [circular_iff_weighted O hz]
  let f := fun k ↦ LearningWithErrors.realAdvantage (problem k) (derived k O)
  have h : negligible (fun k ↦ ENNReal.ofReal |f k - target O L k|) := by
    unfold negligibleTest at ht
    refine negligible_of_le ?_ (negligible_ofReal_add (rows_negligible _ hr)
      (negligible_ofReal_add (negligible_ofReal_add Retain.negligible_loss ht) (rows_negligible _ hi)))
    intro k
    have hsame : f k = LearningWithErrors.realAdvantage (Internal.source (cutoff k) (L k) (modulus k)
        (narrow k)) (observer O L k) := Internal.same (cutoff k) (L k) (narrow k) (derived k O)
    rw [hsame]
    exact ENNReal.ofReal_le_ofReal
      (comparison (cutoff k) (L k) (narrow k) (observer O L k) (size k))
  change negligible (fun k ↦ ENNReal.ofReal (f k)) ↔ _
  constructor
  · intro hf
    refine negligible_of_le ?_ (negligible_ofReal_add hf h)
    intro k
    exact ENNReal.ofReal_le_ofReal (by linarith [neg_le_abs (f k - target O L k)])
  · intro hg
    refine negligible_of_le ?_ (negligible_ofReal_add hg h)
    intro k
    exact ENNReal.ofReal_le_ofReal (by linarith [le_abs_self (f k - target O L k)])


variable (k : ℕ)
local notation "D" => dimension k

local notation "Q" => modulus k
local notation "R" => Nat.choose (dimension k) 2
local notation "Etable" => Errors Q D R
local notation "ZZ" => matrixErrorSampler (dimension k + R) R (narrow k)
local notation "Wide" => MixedBasis.floodCost k

noncomputable def pair (s t : Bits (hidden k)) (C : Seed Q D (size k)) := do
  let H ← $ᵗ Matrix (Fin (size k)) (Index D) (ZMod Q)
  let E ← ZZ
  let x := pad (L k) s
  let y := pad (L k) t
  observer O L k (C * H + E, hash (cutoff k) C x ᵥ* H + Pairs.bottom (cutoff k) y E)

noncomputable def separate := do
  let t ← $ᵗ Bits (hidden k)
  let C ← $ᵗ Seed Q D (size k)
  let s ← $ᵗ Bits (hidden k)
  pair O L k s t C

noncomputable def gap :=
  (Pairs.game O L k true).boolDistAdvantage (separate O L k)

theorem independent_le (hk : 29 ≤ k) :
    tvDist (independent (cutoff k) (L k) (narrow k) (observer O L k) (size k))
      (separate O L k) ≤ Wide := by
  unfold independent separate pair
  apply tvDist_bind_left_le_const'
  intro t
  apply tvDist_bind_left_le_const'
  intro C
  apply tvDist_bind_left_le_const'
  intro s
  apply tvDist_bind_left_le_const'
  intro H
  unfold tvDist
  conv_lhs => arg 2; rw [← SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero
    (ProbComp.sampleIID R (narrow k)) (by simp)]
  apply tvDist_bind_left_le_const
  intro e he
  apply tvDist_bind_left_le_const'
  intro E
  exact Stability.observer_shift k O L hk _ _ e (Pairs.small_error k e he)

theorem compare_gap (hk : 29 ≤ k) :
    |target O L k - gap O L k| ≤ (Wide + Wide) + Wide := by
  have hn := (abs_probOutput_toReal_sub_le_tvDist _ _).trans (Pairs.noisy_le O L k hk)
  have hc := (abs_probOutput_toReal_sub_le_tvDist _ _).trans (independent_le O L k hk)
  unfold target remaining gap ProbComp.boolDistAdvantage
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [show ∀ w x y z : ℝ, w-x-(y-z) = (w-y)-(x-z) from by intros; ring]
  exact (abs_sub _ _).trans (add_le_add hn hc)

theorem negligible_difference :
    negligible (fun k ↦ ENNReal.ofReal |target O L k - gap O L k|) := by
  have hw := MixedBasis.flood_negligible
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add (negligible_ofReal_add hw hw) hw)
  filter_upwards [Filter.eventually_ge_atTop 29] with k hk
  exact ENNReal.ofReal_le_ofReal (compare_gap O L k hk)



theorem circular_iff_copy
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroCost O k)))
    (hr : negligibleTest (fun k ↦ row (narrow k) (Internal.genuine O L k)))
    (hi : negligibleTest (fun k ↦ row (narrow k) (Internal.random O L k)))
    (ht : negligibleTest (test O L)) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (O k))) ↔
    negligible (fun k ↦ ENNReal.ofReal (gap O L k)) := by
  rw [circular_iff_independent O L hz hr hi ht]
  have h := negligible_difference O L
  constructor
  · intro hf
    refine negligible_of_le ?_ (negligible_ofReal_add hf h)
    intro k
    exact ENNReal.ofReal_le_ofReal (by linarith [neg_le_abs (target O L k - gap O L k)])
  · intro hg
    refine negligible_of_le ?_ (negligible_ofReal_add hg h)
    intro k
    exact ENNReal.ofReal_le_ofReal (by linarith [le_abs_self (target O L k - gap O L k)])

end FormalProof4FHE.LWE.GSWOneCircular.Triangle.FreeMask.Extract.Copy
