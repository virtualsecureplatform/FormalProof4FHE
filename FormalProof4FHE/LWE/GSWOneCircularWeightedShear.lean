import FormalProof4FHE.LWE.GSWOneCircularWeightedRetain
import FormalProof4FHE.LWE.GSWOneCircularTangent

/-! # Moving every mixed pair into the public mask before compression -/

open Matrix OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Triangle.FreeMask.Extract.Internal
open GSWSelfKey Recycle Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Retain (Bits part Layout hidden visible)
open FormalProof4FHE.BlockBinary (matrixMaskProblem matrixErrorSampler)

variable {q n d h l : ℕ} [NeZero q] (a : ℕ) (p : Fin l ⊕ Fin h ≃ Fin n)
local notation "r" => n.choose 2
local notation "M" => Errors q n (n.choose 2)

def pad (s : Bits h) := Restriction.join p Bool (fun _ ↦ false, s)

theorem pad_injective : Function.Injective (pad p) :=
  fun _ _ hst ↦ (Prod.mk.inj ((Restriction.join p Bool).injective hst)).2

omit [NeZero q] in
theorem add_bits (u : Bits l) (s : Bits h) :
    binaryEmbed (R := ZMod q) (Restriction.join p Bool (u,s)) =
      binaryEmbed (part p u) + binaryEmbed (pad p s) := by
  funext i
  obtain ⟨i,rfl⟩ := p.surjective i
  cases i <;> simp [binaryEmbed, part, pad, Restriction.join]

omit [NeZero q] in
theorem polar (u : Bits l) (s : Bits h) :
    signal (q := q) a (Restriction.join p Bool (u,s)) =
      signal a (part p u) + signal a (pad p s) +
      binaryEmbed (pad p s) ᵥ* Tangent.slope a (binaryEmbed (part p u)) := by
  funext c
  obtain ⟨i,j,hij,rfl⟩ := covers c
  simp only [signal_rank, Pi.add_apply, add_bits, Tangent.slope, Half.pair_rank,
    vecMul, dotProduct, mul_add, mul_ite, mul_zero, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

def shear (u : Bits l) : Equiv.Perm (Errors q n (n.choose 2)) :=
  let F := fun B : Matrix (Index n) (Index n) (ZMod q) ↦ Tangent.slope a (binaryEmbed (R := ZMod q) (part p u)) * B
  FreeMask.split.trans ((show Equiv.Perm _ from {
    toFun := fun P ↦ (P.1, rows.symm (rows P.2 - F P.1))
    invFun := fun P ↦ (P.1, rows.symm (rows P.2 + F P.1))
    left_inv := by intro P; simp
    right_inv := by intro P; simp }).trans FreeMask.split.symm)

omit [NeZero q] in
theorem reconstruct (u : Bits l) (s : Bits h) (X : Errors q n (n.choose 2)) :
    features a (Restriction.join p Bool (u,s)) ᵥ* shear a p u X =
      features a (pad p s) ᵥ* X + features a (part p u) ᵥ* shear a p u X := by
  obtain ⟨P,rfl⟩ := FreeMask.split.symm.surjective X
  simp only [shear, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.coe_fn_mk,
    linear, polar, add_bits, add_vecMul, vecMul_sub, vecMul_vecMul]
  abel

variable (χ : ProbComp (ZMod q)) (K : Test q n (n.choose 2))

def simulate : Test q n (n.choose 2) := fun X ↦ do
  let u ← $ᵗ Bits l
  let A := shear a p u X.1
  K (A, X.2 + features a (part p u) ᵥ* A)

def source (q : ℕ) [NeZero q] (χ : ProbComp (ZMod q)) :=
  embeddedBatchProblem (n+n.choose 2) (n.choose 2) ($ᵗ Bits h)
    (fun s ↦ features (q := q) a (pad p s)) χ

theorem real_law :
    evalDist (LearningWithErrors.realExperiment (source a p q χ) (simulate a p K)) =
      evalDist (LearningWithErrors.realExperiment (weighted χ n (n.choose 2) a) K) := by
  simp only [LearningWithErrors.realExperiment, LearningWithErrors.distr, source, weighted,
    embeddedBatchProblem, simulate, bind_assoc, pure_bind]
  rw [evalDist_bind_bind_swap]
  conv_rhs =>
    rw [evalDist_bind_bind_swap, ← Restriction.split_draw (Restriction.join p Bool)]
    rw [evalDist_bind_bind_swap]
  refine evalDist_bind_congr' _ fun s ↦ ?_
  rw [Restriction.rotate]
  refine evalDist_bind_congr' _ fun u ↦ ?_
  conv_rhs => rw [← evalDist_bind_bijective_uniform_cross _ (shear (q := q) a p u).bijective]
  simp only [reconstruct, add_right_comm]

theorem uniform_law :
    evalDist (LearningWithErrors.randomExperiment (source a p q χ) (simulate a p K)) =
      evalDist (LearningWithErrors.randomExperiment (weighted χ n (n.choose 2) a) K) := by
  simp only [LearningWithErrors.randomExperiment, LearningWithErrors.uniformDistr, source, weighted,
    embeddedBatchProblem, simulate, bind_assoc, pure_bind]
  rw [Restriction.rotate]
  conv_rhs => rw [← SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero
    ($ᵗ Bits l) (by simp)]
  refine evalDist_bind_congr' _ fun u ↦ ?_
  conv_rhs => rw [← evalDist_bind_bijective_uniform_cross _ (shear (q := q) a p u).bijective]
  refine evalDist_bind_congr' _ fun X ↦ ?_
  exact evalDist_bind_bijective_uniform_cross _
    (AddGroup.addRight_bijective (features a (part p u) ᵥ* shear a p u X))
    (fun y ↦ K (shear a p u X,y))

theorem same :
    LearningWithErrors.realAdvantage (weighted χ n (n.choose 2) a) K =
      LearningWithErrors.realAdvantage (source a p q χ) (simulate a p K) := by
  rw [advantage_eq_boolDistAdvantage, advantage_eq_boolDistAdvantage]
  unfold ProbComp.boolDistAdvantage
  rw [probOutput_congr rfl (real_law a p χ K), probOutput_congr rfl (uniform_law a p χ K)]

local notation "Z" => matrixErrorSampler (n+n.choose 2) (n.choose 2) χ
local notation "MP" => matrixMaskProblem (n+n.choose 2) d (n.choose 2) χ

def active (X : Matrix (Fin d) (Index n) (ZMod q) × Errors q n (n.choose 2)) := do
  let s ← $ᵗ Bits h
  let e ← ProbComp.sampleIID (n.choose 2) χ
  K (X.2, features a (pad p s) ᵥ* X.2 + e)

theorem active_uniform :
    evalDist (LearningWithErrors.randomExperiment MP (active a p χ K)) =
      evalDist (LearningWithErrors.realExperiment (source a p q χ) K) := by
  simp only [LearningWithErrors.randomExperiment, matrixMaskProblem, LearningWithErrors.uniformDistr,
    LearningWithErrors.realExperiment, source, embeddedBatchProblem, LearningWithErrors.distr,
    bind_assoc, pure_bind, active]
  exact SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero _ (by simp) _

def noisy (d : ℕ) := do
  let C ← $ᵗ Seed q n d
  let s ← $ᵗ Bits h
  let H ← $ᵗ Matrix (Fin d) (Index n) (ZMod q)
  let e ← ProbComp.sampleIID (n.choose 2) χ
  let E ← Z
  K (C * H + E, hash a C (pad p s) ᵥ* H + features a (pad p s) ᵥ* E + e)

theorem active_real :
    evalDist (LearningWithErrors.realExperiment MP (active a p χ K)) =
      evalDist (noisy a p χ K d) := by
  simp only [LearningWithErrors.realExperiment, matrixMaskProblem, LearningWithErrors.distr,
    bind_assoc, pure_bind, active, noisy, hash, vecMul_add, vecMul_vecMul]
  rw [evalDist_bind_bind_swap]
  refine evalDist_bind_congr' _ fun C ↦ ?_
  conv_rhs => rw [evalDist_bind_bind_swap]
  refine evalDist_bind_congr' _ fun H ↦ ?_
  rw [evalDist_bind_bind_swap]
  refine evalDist_bind_congr' _ fun s ↦ ?_
  rw [evalDist_bind_bind_swap]

def clean (d : ℕ) :=
  LeftoverHash.hashed (fun C : Seed q n d ↦ fun s ↦ hash a C (pad p s)) >>= post χ Z K

theorem compression (d : ℕ) :
    (clean a p χ K d).boolDistAdvantage (blind Z K d) ≤ loss q h d +
      LearningWithErrors.realAdvantage (binary d (n.choose 2) χ) (liftTest Z K) := by
  rw [advantage_eq_boolDistAdvantage]
  unfold ProbComp.boolDistAdvantage
  rw [probOutput_congr rfl (lifted_real (d := d) χ Z K),
    probOutput_congr rfl (lifted_uniform (d := d) χ Z K)]
  refine (abs_sub_le _ _ _).trans (add_le_add ?_ le_rfl)
  have he := Retain.extract (q := q) (d := d) a (pad p) (pad_injective p) 0
  have heq : Retain.rekey (q := q) (d := d) a (pad p) 0 =
      (fun C ↦ fun s ↦ hash a C (pad p s)) := by
    funext C s
    simp [Retain.rekey]
  rw [heq] at he
  exact (abs_probOutput_toReal_sub_le_tvDist _ _).trans
    ((tvDist_bind_right_le (post χ Z K) _ _).trans he)

noncomputable def remaining (d : ℕ) :=
  (noisy a p χ K d).boolDistAdvantage (clean a p χ K d)

private theorem chain (a b c d e : ℝ) :
    |(|a-e| - |b-c|)| ≤ |b-a| + (|c-d| + |d-e|) := by
  apply (abs_abs_sub_abs_le _ _).trans
  rw [show a-e-(b-c) = (a-b) + ((c-d)+(d-e)) by ring]
  exact (abs_add_le _ _).trans (add_le_add (le_of_eq (abs_sub_comm _ _)) (abs_add_le _ _))


theorem comparison [NeZero (n+n.choose 2)] (d : ℕ) :
    |LearningWithErrors.realAdvantage (source a p q χ) K - remaining a p χ K d| ≤
      rowCost χ (active (d := d) a p χ K) +
      ((loss q h d + LearningWithErrors.realAdvantage (binary d (n.choose 2) χ) (liftTest Z K)) +
        rowCost χ (inactive (d := d) K)) := by
  refine le_trans ?_ (add_le_add le_rfl (add_le_add (compression a p χ K d) le_rfl))
  unfold rowCost
  rw [← mask_cost, ← mask_cost, advantage_eq_boolDistAdvantage,
    advantage_eq_boolDistAdvantage, advantage_eq_boolDistAdvantage]
  unfold remaining ProbComp.boolDistAdvantage
  rw [probOutput_congr rfl (active_real (d := d) a p χ K),
    probOutput_congr rfl (active_uniform (d := d) a p χ K),
    probOutput_congr rfl (inactive_real (d := d) χ K),
    probOutput_congr rfl (inactive_uniform (d := d) χ K a)]
  exact chain _ _ _ _ _

omit [NeZero q] in
theorem external_zero (s : Bits h) (i : Fin l) :
    features (q := q) a (pad p s) (finSumFinEquiv (.inl (p (.inl i)))) = 0 := by
  simp [features, pad, Restriction.join, binaryEmbed]

omit [NeZero q] in
theorem incident_zero (s : Bits h) (i : Fin l) (j : Fin n) (hj : p (.inl i) ≠ j) :
    features (q := q) a (pad p s) (finSumFinEquiv (.inr (slot _ _ hj))) = 0 := by
  simp only [features, Equiv.symm_apply_apply, Sum.elim_inr, signal_slot]
  simp [pad, Restriction.join, binaryEmbed]

attribute [local instance] Retain.full_ne

variable (O : ∀ k, ViewObserver k) (L : ∀ k, Layout k)

noncomputable def observer (k : ℕ) :=
  simulate (cutoff k) (L k) (derived k O)

noncomputable def genuine (k : ℕ) : Driver k :=
  active (cutoff k) (L k) (narrow k) (observer O L k)

noncomputable def random (k : ℕ) : Driver k :=
  inactive (observer O L k)

noncomputable def short (k : ℕ) :=
  liftTest (d := size k)
    (matrixErrorSampler (dimension k + (dimension k).choose 2) (samples k) (narrow k))
    (observer O L k)

noncomputable def target (k : ℕ) :=
  remaining (cutoff k) (L k) (narrow k) (observer O L k) (size k)

theorem circular_iff_internal
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroCost O k)))
    (hr : negligibleTest (fun k ↦ row (narrow k) (genuine O L k)))
    (hi : negligibleTest (fun k ↦ row (narrow k) (random O L k)))
    (ht : negligibleTest (short O L)) :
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
    have hsame : f k = LearningWithErrors.realAdvantage (source (cutoff k) (L k) (modulus k)
        (narrow k)) (observer O L k) := same (cutoff k) (L k) (narrow k) (derived k O)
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

end FormalProof4FHE.LWE.GSWOneCircular.Triangle.FreeMask.Extract.Internal
