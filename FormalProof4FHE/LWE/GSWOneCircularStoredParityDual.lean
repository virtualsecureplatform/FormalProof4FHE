import FormalProof4FHE.LWE.GSWOneCircularStoredParityLift

/-! # A binary LWE test for the uniform matrix kernel problem -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Dual
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open LatticeCrypto TFHE.NoiseBounds

section Generic
variable {q m : ℕ} [NeZero q]
local notation "V" => Fin m → ZMod q

def mag (x : ZMod q) := (centeredRepr x).natAbs

theorem far (z : V) (hz : z ≠ 0) (B : ℕ) (hb : 8*B < q) :
    ∃ v : V, 2*B < mag (v ⬝ᵥ z) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
  obtain ⟨v,_,hv⟩ := Finset.exists_max_image Finset.univ
    (fun w : V ↦ mag (w ⬝ᵥ z)) Finset.univ_nonempty
  refine ⟨v,?_⟩
  have hp : 0 < mag (v ⬝ᵥ z) := by
    refine lt_of_lt_of_le ?_ (hv (Pi.single i 1) (Finset.mem_univ _))
    rw [single_dotProduct,one_mul]
    apply Nat.pos_of_ne_zero
    intro he
    apply hi
    change z i = 0
    rw [centeredRepr_intCast (z i),Int.natAbs_eq_zero.mp he,Int.cast_zero]
  by_contra! h
  have hh := hv (v+v) (Finset.mem_univ _)
  let a := centeredRepr (v ⬝ᵥ z)
  have he : (v+v) ⬝ᵥ z = ((a+a:ℤ) : ZMod q) := by
    rw [add_dotProduct,Int.cast_add]
    simp only [a,← centeredRepr_intCast]
  have ha : a.natAbs ≤ 2*B := h
  have hd : 0 < a.natAbs := hp
  unfold mag at hh
  rw [he,centeredRepr_intCast_eq_of_natAbs_le _ (b := 4*B) (by omega) (by omega)] at hh
  change (a+a).natAbs ≤ a.natAbs at hh
  omega

noncomputable def close (B : ℕ) (z y : V) : ℝ :=
  if mag (y ⬝ᵥ z) ≤ B then 1 else 0

theorem half (z : V) (hz : z ≠ 0) (B : ℕ) (hb : 8*B < q) :
    expectation ($ᵗ V) (close B z) ≤ 1/2 := by
  obtain ⟨v,hv⟩ := far z hz B hb
  have he : expectation ($ᵗ V) (fun y ↦ close B z (y+v)) = expectation ($ᵗ V) (close B z) := by
    rw [SquaredBias.expectation_uniform_eq_sum_div,SquaredBias.expectation_uniform_eq_sum_div]
    exact congrArg (· / _) (Equiv.sum_comp (Equiv.addRight v) (close B z))
  have hu : expectation ($ᵗ V) (close B z) + expectation ($ᵗ V) (fun y ↦ close B z (y+v)) ≤ 1 := by
    rw [← expectation_add]
    conv_rhs => rw [← expectation_const ($ᵗ V) 1]
    apply Span.mono_E
    intro y
    unfold close
    split <;> split <;> try norm_num
    rename_i ha hc
    have h := (centeredRepr_sub_natAbs_le _ _).trans (Nat.add_le_add hc ha)
    rw [add_dotProduct,add_sub_cancel_left] at h
    exact (not_lt.mpr (by unfold mag; omega) hv).elim
  linarith

end Generic

def countCols (k : ℕ) := Fintype.card (Coords k)
noncomputable def order (k : ℕ) : Fin (countCols k) ≃ Coords k := (Fintype.equivFin _).symm

abbrev MatrixIn (k : ℕ) := Mat (modulus k) (depth k) (countCols k)
abbrev Row (k : ℕ) := Vec (modulus k) (countCols k)

noncomputable def reorder (k : ℕ) : MatrixIn k ≃ Columns k where
  toFun A i j := A j ((order k).symm i)
  invFun C := Matrix.of fun j i ↦ C (order k i) j
  left_inv A := by ext; simp
  right_inv C := by funext i j; simp

def limit (k : ℕ) := countCols k * (narrowPrecision k * wideRadius k)

theorem cancel (k : ℕ) (A : MatrixIn k) (u : Solution k)
    (hu : Solves k (reorder k A) u) (s : Fin (depth k) → ZMod (modulus k))
    (e : Row k) (he : ∀ j, mag (e j) ≤ narrowPrecision k) :
    mag ((vecMul s A + e) ⬝ᵥ (u ∘ order k)) ≤ limit k := by
  have hz : A *ᵥ (u ∘ order k) = 0 := by
    refine Eq.trans ?_ hu.2.2
    funext j
    change (∑ i, A j i * u (order k i)) = ∑ c, A j ((order k).symm c) * u c
    exact Fintype.sum_equiv (order k) (fun i ↦ A j i * u (order k i))
      (fun c ↦ A j ((order k).symm c) * u c) (by intro i; simp)
  rw [add_dotProduct,← dotProduct_mulVec,hz,dotProduct_zero,zero_add]
  unfold mag dotProduct
  refine (centeredRepr_finset_sum_natAbs_le _ _).trans ?_
  refine (Finset.sum_le_sum (fun i _ ↦ (centeredRepr_mul_natAbs_le _ _).trans
    (Nat.mul_le_mul (he i) (hu.2.1 (order k i))))).trans ?_
  simp [limit]

open scoped Classical

variable (k : ℕ) (S : Columns k → ProbComp (Solution k))

noncomputable def test (X : MatrixIn k × Row k) : ProbComp Bool := do
  let u ← S (reorder k X.1)
  return decide (Solves k (reorder k X.1) u ∧ mag (X.2 ⬝ᵥ (u ∘ order k)) ≤ limit k)

noncomputable def yes (A : MatrixIn k) (u : Solution k) : ℝ :=
  if Solves k (reorder k A) u then 1 else 0

noncomputable def score (A : MatrixIn k) :=
  expectation (S (reorder k A)) (yes k A)

theorem success :
    successOn k S ($ᵗ Columns k) = expectation ($ᵗ MatrixIn k) (score k S) := by
  unfold successOn
  rw [← probOutput_congr (rfl : true = true)
    (evalDist_bind_bijective_uniform_cross (reorder k) (reorder k).bijective (checkSolution k S))]
  rw [PartialSearch.event]
  apply congrArg (expectation _)
  funext A
  rw [checkSolution,map_eq_bind_pure_comp,PartialSearch.event]
  apply congrArg (expectation _)
  funext u
  by_cases h : Solves k (reorder k A) u <;> simp [yes,probOutput_pure,h]

theorem accepts (A : MatrixIn k) (b : Row k) :
    Pr[= true | test k S (A,b)].toReal = expectation (S (reorder k A))
      (fun u ↦ yes k A u * close (limit k) (u ∘ order k) b) := by
  rw [test,PartialSearch.event]
  apply congrArg (expectation _)
  funext u
  by_cases h : Solves k (reorder k A) u <;>
    by_cases g : mag (b ⬝ᵥ (u ∘ order k)) ≤ limit k <;> simp [yes,close,probOutput_pure,h,g]

abbrev problem := binary (depth k) (countCols k) (narrow k)

theorem real :
    Pr[= true | LearningWithErrors.realExperiment (problem k) (test k S)].toReal =
      successOn k S ($ᵗ Columns k) := by
  rw [success]
  simp only [LearningWithErrors.realExperiment,problem,LearningWithErrors.distr,
    binary,embeddedBatchProblem,bind_assoc,pure_bind]
  rw [PartialSearch.event]
  apply congrArg (expectation _)
  funext A
  rw [PartialSearch.event,← expectation_const ($ᵗ (Fin (depth k) → Bool)) (score k S A)]
  apply congrArg (expectation _)
  funext s
  rw [PartialSearch.event,← expectation_const (ProbComp.sampleIID (countCols k) (narrow k))
    (score k S A)]
  apply expectation_congr_on_support
  intro e he
  rw [accepts,score]
  apply congrArg (expectation _)
  funext u
  by_cases hu : Solves k (reorder k A) u
  · have hb := cancel k A u hu (binaryEmbed s) e (fun j ↦ narrow_support_bound k _
      (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply _ _ e he j))
    rw [close,ite_eq_left hb,mul_one]
  simp [yes,hu]

theorem blind (hk : 8 * limit k < modulus k) :
    Pr[= true | LearningWithErrors.randomExperiment (problem k) (test k S)].toReal ≤
      (1/2:ℝ) * successOn k S ($ᵗ Columns k) := by
  rw [success,← expectation_const_mul]
  simp only [LearningWithErrors.randomExperiment,problem,LearningWithErrors.uniformDistr,
    binary,embeddedBatchProblem,bind_assoc,pure_bind]
  rw [PartialSearch.event]
  apply Span.mono_E
  intro A
  rw [PartialSearch.event]
  simp_rw [accepts]
  rw [Public.swap _ _ (fun b u ↦ yes k A u * close (limit k) (u ∘ order k) b),
    score,← expectation_const_mul]
  apply Span.mono_E
  intro u
  rw [expectation_const_mul]
  by_cases hu : Solves k (reorder k A) u
  · have hn : u ∘ order k ≠ 0 := by
      intro h
      apply hu.1
      funext j
      obtain ⟨i,rfl⟩ := (order k).surjective j
      exact congrFun h i
    simp only [yes,hu,ite_true,one_mul,mul_one]
    exact half _ hn _ hk
  simp [yes,hu]

theorem finite (hk : 8 * limit k < modulus k) :
    successOn k S ($ᵗ Columns k) ≤ 2 * LearningWithErrors.realAdvantage (problem k) (test k S) := by
  rw [advantage_eq_boolDistAdvantage,ProbComp.boolDistAdvantage,real]
  have hb := blind k S hk
  linarith [le_abs_self (successOn k S ($ᵗ Columns k) -
    Pr[= true | LearningWithErrors.randomExperiment (problem k) (test k S)].toReal)]

theorem room : ∀ᶠ j in Filter.atTop, 8 * limit j < modulus j := by
  let D : Polynomial ℕ := 2 * (Polynomial.X + 1)^5
  filter_upwards [eventually_polynomial_lt (8 * ((1 + (D + (D + D + Polynomial.X + 1))) *
    (Polynomial.X+1)^4)), Filter.eventually_ge_atTop 1] with j h hj
  simp only [D,Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_ofNat,Polynomial.eval_mul,
    Polynomial.eval_X,Polynomial.eval_pow] at h
  have hn : dimension j = 2 * scale j ^ 5 := by
    simp [dimension,RecursiveFeatureBootstrapParameters.dimension,
      RecursiveFeaturePublicKeyParameters.dimension,binaryDimension]
  have hc : countCols j = 1+(dimension j+rows j) := by
    simp only [countCols,Coords,Fintype.card_sum,Fintype.card_unit,Fintype.card_fin]
  have hr : rows j ≤ dimension j + dimension j + j + 1 :=
    Nat.succ_le_succ (Nat.div_le_self _ _)
  rw [← radius_eq j hj,limit,← Nat.mul_assoc (countCols j),← Nat.mul_assoc,hc]
  apply Nat.mul_lt_mul_of_pos_right _ (by unfold wideRadius GSWOneCircular.weight radius; positivity)
  refine lt_of_lt_of_le ?_ (Nat.pow_le_pow_right (by decide : 0<2)
    (show j ≤ scale j by unfold scale; omega))
  refine lt_of_le_of_lt ?_ h
  rw [hn] at hr ⊢
  unfold narrowPrecision scale at *
  gcongr

theorem secure (A : ∀ j, Columns j → ProbComp (Solution j))
    (hl : negligible (fun j ↦ ENNReal.ofReal
      (LearningWithErrors.realAdvantage (problem j) (test j (A j))))) :
    negligible (fun j ↦ ENNReal.ofReal (successOn j (A j) ($ᵗ Columns j))) := by
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add hl hl)
  filter_upwards [room] with j hj
  apply ENNReal.ofReal_le_ofReal
  rw [← two_mul]
  exact finite j _ hj

theorem lifted (P : ∀ j, Lift.Probe j) (A : ∀ j, Lift.Algorithm j)
    (hl : negligible (fun j ↦ ENNReal.ofReal (LearningWithErrors.realAdvantage
      (problem j) (test j (Lift.solve j (Lift.sections j) (P j) (A j)))))) :
    negligible (fun j ↦ ENNReal.ofReal (Lift.success j (P j) (A j))) :=
  Lift.concrete_transfer P A (secure _ hl)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Dual
