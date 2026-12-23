import FormalProof4FHE.LWE.GSWOneCircularTensorPivot
import FormalProof4FHE.LWE.GSWOneCircularStoredParityProjection

/-! # Lifting a uniform SIS matrix to mask and additive body observations -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open LeftoverHash

section Algebra
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] (L : X →+ Y) (R : Y → X)

def adjust (y : Y) (x : X) := x + R (y - L x)

theorem projects (hr : Function.RightInverse R L) (y : Y) (x : X) :
    L (adjust L R y x) = y := by
  rw [adjust,map_add,hr _,add_sub_cancel]

def shuffle : X × Y ≃ X × Y where
  toFun p := (adjust L R p.2 p.1, p.2 - L p.1)
  invFun p := (p.1 - R p.2,p.2 + L (p.1 - R p.2))
  left_inv := by rintro ⟨x,y⟩; simp [adjust]
  right_inv := by rintro ⟨x,y⟩; simp [adjust]

variable [Fintype X] [Fintype Y] [SampleableType X] [SampleableType Y]

theorem lift_uniform (hr : Function.RightInverse R L) (F : Y → X → ProbComp Bool) :
    evalDist (do
      let y ← $ᵗ Y
      let x ← $ᵗ X
      F y (adjust L R y x)) =
    evalDist (($ᵗ X) >>= fun x ↦ F (L x) x) := by
  let G := fun p : X × Y ↦ F (L p.1) p.1
  have he := evalDist_bind_bijective_uniform_cross (shuffle L R) (shuffle L R).bijective G
  rw [evalDist_bind,← FiniteProduct.evalDist_independent_uniform_product,← evalDist_bind] at he
  conv_rhs at he => rw [evalDist_bind,← FiniteProduct.evalDist_independent_uniform_product,
    ← evalDist_bind]
  simp only [bind_assoc,pure_bind,G,shuffle,Equiv.coe_fn_mk,projects L R hr] at he
  rw [evalDist_bind_bind_swap]
  refine he.trans ?_
  refine evalDist_bind_congr' _ fun x ↦ ?_
  exact SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero ($ᵗ Y) (by simp) _

end Algebra

section Generic
variable {q n : ℕ} [NeZero q] {G : Type} [AddCommGroup G] [Fintype G]
  (g : GSWGadget.Parameters q) (p : ℕ)
local notation "M" => errorCount g n p
local notation "Raw" => BatchTranscript (ZMod q) n (errorCount g n p)

theorem sketch (χ : ProbComp (ZMod q)) (L : Vec q M →+ G)
    (K : Mat q n M → G → ProbComp Bool) :
    (real g n p χ >>= fun v ↦
      let X := GSWMixedStoredView.readView g (maskingView g v)
      K X.1 (L X.2)).boolDistAdvantage
      (($ᵗ Raw) >>= fun X ↦ K X.1 (L X.2)) ≤ Real.sqrt (Fintype.card G / (2:ℝ)^n) / 2 := by
  classical
  let _ : Fintype L.range := Fintype.ofFinite _
  let _ : SampleableType L.range := SampleableType.ofFintype _
  have hs : Function.Surjective L.rangeRestrict := by
    rintro ⟨_,x,rfl⟩
    exact ⟨x,rfl⟩
  let D : Observer g n p := fun v ↦
    let X := GSWMixedStoredView.readView g (maskingView g v)
    K X.1 (L X.2)
  let J := fun A (y : L.range) ↦ K A y.val
  have hd : Sketch.reads g p D L.rangeRestrict J := by
    intro A b
    simp only [D,GSWMixedStoredView.readView_storeTranscript]
    rfl
  have hi : evalDist (LeftoverHash.ideal >>= Sketch.post g p χ L.rangeRestrict J) =
      evalDist (($ᵗ Raw) >>= fun X ↦ K X.1 (L X.2)) := by
    rw [evalDist_bind,SeededProductTV.evalDist_ideal_eq_joint,← evalDist_bind]
    conv_rhs => rw [evalDist_bind,← FiniteProduct.evalDist_independent_uniform_product,
      ← evalDist_bind]
    simp only [SeededProductTV.joint,bind_assoc,pure_bind,Sketch.post]
    refine evalDist_bind_congr' _ fun A ↦ ?_
    refine Eq.trans ?_ (push _ hs (J A)).symm
    rw [evalDist_bind_bind_swap]
    conv_rhs => rw [← SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero
      (ProbComp.sampleIID M χ) (by simp)]
    refine evalDist_bind_congr' _ fun e ↦ ?_
    exact evalDist_bind_bijective_uniform_cross (Equiv.addRight (L.rangeRestrict e))
      (Equiv.addRight (L.rangeRestrict e)).bijective (J A)
  change (real g n p χ >>= D).boolDistAdvantage _ ≤ _
  unfold ProbComp.boolDistAdvantage
  rw [probOutput_congr rfl (Sketch.real_law g p χ _ _ _ hd),
    ← probOutput_congr (rfl : true = true) hi]
  refine (abs_probOutput_toReal_sub_le_tvDist _ _).trans
    ((tvDist_bind_right_le _ _ _).trans ((Sketch.distance _ (Sketch.signal (n := n) g p) hs).trans ?_))
  exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (Fintype.card_le_of_injective Subtype.val Subtype.val_injective))
      (by positivity))) (by norm_num)

end Generic

abbrev Image (k : ℕ) := Block k × Reduced k
abbrev Sections (k : ℕ) := HSeed k → Image k → Batch k

def project (k : ℕ) (H : HSeed k) : Batch k →+ Image k where
  toFun X := (compressRows (compress (index k) H) X.1,compress (index k) H X.2)
  map_zero' := Prod.ext (map_zero _) (map_zero _)
  map_add' _ _ := Prod.ext (map_add _ _ _) (map_add _ _ _)

def Good (k : ℕ) (R : Sections k) :=
  ∀ H, Tensor.Difference.coversAll H → Function.RightInverse (R H) (project k H)

theorem exists_sections (k : ℕ) : ∃ R : Sections k, Good k R := by
  classical
  have hs (H : HSeed k) (Y : Image k) :
      ∃ X, Tensor.Difference.coversAll H → project k H X = Y := by
    by_cases h : Tensor.Difference.coversAll H
    · obtain ⟨A,hA⟩ := onto_rows _ (onto (index k) H h) Y.1
      obtain ⟨b,hb⟩ := onto (index k) H h Y.2
      exact ⟨(A,b),fun _ ↦ Prod.ext hA hb⟩
    exact ⟨0,fun hh ↦ (h hh).elim⟩
  choose R hr using hs
  exact ⟨R,fun H h Y ↦ hr H Y h⟩

def rebuild (k : ℕ) (R : Sections k) (C : Columns k) (X : Batch k) : Batch k :=
  let p := (combine k).symm C
  adjust (project k p.1) (R p.1) p.2 X

def observeBatch {G : Type} [AddCommGroup G] (k : ℕ) (W : HSeed k → Body k →+ G)
    (D : Columns k → Mask k → G → ProbComp Bool)
    (H : HSeed k) (X : Batch k) :=
  let Y := project k H X
  D (pack k H Y.1 Y.2) X.1 (W H X.2)

def simulateTest {G : Type} [AddCommGroup G] (k : ℕ) (R : Sections k) (W : HSeed k → Body k →+ G)
    (D : Columns k → Mask k → G → ProbComp Bool) (C : Columns k) := do
  let X ← $ᵗ Batch k
  let Y := rebuild k R C X
  D C Y.1 (W ((combine k).symm C).1 Y.2)

variable {G : Type} [AddCommGroup G] [Fintype G]

variable (k : ℕ) (R : Sections k) (W : HSeed k → Body k →+ G)
  (D : Columns k → Mask k → G → ProbComp Bool)

omit [Fintype G] in
theorem conditional_lift (hr : Good k R) (H : HSeed k) (hh : Tensor.Difference.coversAll H) :
    evalDist (do
      let A ← $ᵗ Block k
      let b ← $ᵗ Reduced k
      simulateTest k R W D (pack k H A b)) =
    evalDist (($ᵗ Batch k) >>= observeBatch k W D H) := by
  let F := fun (Y : Image k) (X : Batch k) ↦ D (pack k H Y.1 Y.2) X.1 (W H X.2)
  have he := lift_uniform (project k H) (R H) (hr H hh) F
  rw [evalDist_bind,← FiniteProduct.evalDist_independent_uniform_product,← evalDist_bind] at he
  simp only [bind_assoc,pure_bind] at he
  exact he

theorem conditional_bound (hr : Good k R) (H : HSeed k) (hh : Tensor.Difference.coversAll H) :
    (real (native k) (dimension k) (publicSamples k) (fresh k) >>= fun v ↦
      D (matrix k H v) (raw k v).1 (W H (raw k v).2)).boolDistAdvantage
        (do
          let A ← $ᵗ Block k
          let b ← $ᵗ Reduced k
          simulateTest k R W D (pack k H A b)) ≤
      Real.sqrt (Fintype.card (Reduced k × G) / (2:ℝ)^dimension k) / 2 := by
  unfold ProbComp.boolDistAdvantage
  rw [probOutput_congr rfl (conditional_lift k R W D hr H hh)]
  let L := compress (index k) H
  exact sketch (native k) (publicSamples k) (fresh k) (L.prod (W H))
    (fun A y ↦ D (pack k H (compressRows L A) y.1) A y.2)

def original := do
  let H ← $ᵗ HSeed k
  let v ← real (native k) (dimension k) (publicSamples k) (fresh k)
  D (matrix k H v) (raw k v).1 (W H (raw k v).2)

theorem bound (hr : Good k R) :
    (original k W D).boolDistAdvantage (($ᵗ Columns k) >>= simulateTest k R W D) ≤
      Real.sqrt (Fintype.card (Reduced k × G) / (2:ℝ)^dimension k) / 2 +
      Real.sqrt ((modulus k:ℝ)^depth k / 2^rows k) := by
  classical
  let bad := fun H : HSeed k ↦ ¬ Tensor.Difference.coversAll H
  have hb : Pr[bad | $ᵗ HSeed k].toReal ≤ Real.sqrt ((modulus k:ℝ)^depth k / 2^rows k) := by
    simpa only [Reduced,Vec,Fintype.card_fun,Fintype.card_fin,ZMod.card,Nat.cast_pow] using
      Tensor.Difference.failure bad (fun _ h hn ↦ hn h)
  unfold ProbComp.boolDistAdvantage
  rw [← probOutput_congr (rfl : true = true) (independent k (simulateTest k R W D))]
  refine le_trans (average_bound _ _ _ bad (by positivity :
    0 ≤ Real.sqrt (Fintype.card (Reduced k × G) / (2:ℝ)^dimension k) / 2) ?_)
    (add_le_add le_rfl hb)
  exact fun H h ↦ conditional_bound k R W D hr H (not_not.mp h)

def budget (j : ℕ) := scale j ^ 3
abbrev Extra (j : ℕ) := Vec (modulus j) (budget j)
abbrev Probe (j : ℕ) := HSeed j → Body j →+ Extra j

theorem room (hk : 3 ≤ k) :
    Real.sqrt (Fintype.card (Reduced k × Extra k) / (2:ℝ)^dimension k) ≤ (1/2:ℝ)^k := by
  have hn : dimension k = 2 * scale k ^ 5 := by
    simp [dimension,RecursiveFeatureBootstrapParameters.dimension,
      RecursiveFeaturePublicKeyParameters.dimension,binaryDimension]
  have hu : 2*k ≤ scale k ^ 4 := by
    have h : scale k ^ 2 ≤ scale k ^ 4 :=
      Nat.pow_le_pow_right (by unfold scale; omega) (by decide)
    unfold scale at *
    nlinarith
  have hm : modulus k ^ (depth k + budget k) * 2^(2*k) ≤ 2^dimension k := by
    unfold modulus depth budget
    rw [← pow_mul,← pow_add,hn]
    apply Nat.pow_le_pow_right (by decide)
    have hs : 2 * scale k ^ 4 ≤ scale k ^ 5 := by
      rw [show 5 = 1+4 by decide,pow_add,pow_one]
      exact Nat.mul_le_mul_right _ (by unfold scale; omega)
    nlinarith
  simp only [Fintype.card_prod,Reduced,Extra,Vec,Fintype.card_fun,Fintype.card_fin,ZMod.card,
    ← pow_add]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [div_pow,one_pow,div_pow,one_pow,← pow_mul,Nat.mul_comm k 2]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [one_mul]
  exact_mod_cast hm

theorem indistinguishable (S : ∀ j, Sections j) (hs : ∀ j, Good j (S j))
    (P : ∀ j, Probe j) (T : ∀ j, Columns j → Mask j → Extra j → ProbComp Bool) :
    negligible (fun j ↦ ENNReal.ofReal ((original j (P j) (T j)).boolDistAdvantage
      (($ᵗ Columns j) >>= simulateTest j (S j) (P j) (T j)))) := by
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add
    DiscreteGaussianTail.half_pow_negligible DiscreteGaussianTail.half_pow_negligible)
  filter_upwards [Filter.eventually_ge_atTop 3] with j hj
  apply ENNReal.ofReal_le_ofReal
  exact (bound j (S j) (P j) (T j) (hs j)).trans (add_le_add
    ((div_le_self (Real.sqrt_nonneg _) (by norm_num)).trans (room j hj))
    (Projection.exponential j _ (entropy j hj).2))

abbrev Algorithm (j : ℕ) := Columns j → Mask j → Extra j → ProbComp (Solution j)

def solve (P : Probe k) (A : Algorithm k) (C : Columns k) := do
  let X ← $ᵗ Batch k
  let Y := rebuild k R C X
  A C Y.1 (P ((combine k).symm C).1 Y.2)

open scoped Classical

noncomputable def verify (A : Algorithm k) (C : Columns k) (M : Mask k) (y : Extra k) :=
  (fun u ↦ decide (Solves k C u)) <$> A C M y

noncomputable def success (P : Probe k) (A : Algorithm k) :=
  Pr[= true | original k P (verify k A)].toReal

theorem check_eq (P : Probe k) (A : Algorithm k) :
    checkSolution k (solve k R P A) = simulateTest k R P (verify k A) := by
  funext C
  simp only [checkSolution,solve,map_bind,simulateTest,verify]

theorem solver_transfer (S : ∀ j, Sections j) (hs : ∀ j, Good j (S j))
    (P : ∀ j, Probe j) (A : ∀ j, Algorithm j)
    (h : negligible (fun j ↦ ENNReal.ofReal
      (successOn j (solve j (S j) (P j) (A j)) ($ᵗ Columns j)))) :
    negligible (fun j ↦ ENNReal.ofReal (success j (P j) (A j))) := by
  have hu := indistinguishable S hs P (fun j ↦ verify j (A j))
  refine negligible_of_le ?_ (negligible_ofReal_add hu h)
  intro j
  apply ENNReal.ofReal_le_ofReal
  unfold success successOn ProbComp.boolDistAdvantage
  rw [check_eq]
  exact sub_le_iff_le_add.mp (le_abs_self _)

section Elimination
variable {q r d : ℕ} [NeZero q]

def signed (H : Seed q r d) : Seed q (r+r) d :=
  Fin.addCases H (fun i ↦ -H i)

omit [NeZero q] in
theorem covers (H : Seed q r d) (hh : Tensor.Difference.coversAll H) :
    Function.Surjective (binarySubsetSum (signed H)) := by
  intro y
  obtain ⟨a,b,rfl⟩ := hh y
  refine ⟨Fin.addCases a b,?_⟩
  unfold binarySubsetSum
  rw [Fin.sum_univ_add]
  simp only [signed,Fin.addCases_left,Fin.addCases_right,sub_eq_add_neg,← Finset.sum_neg_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by split <;> simp

def liftVector (H : Seed q r d) (y : Vec q d) : Vec q r :=
  let w := Tensor.Frame.Pivot.compute (Recycle.rows (signed H)) d *ᵥ y
  fun i ↦ w (Fin.castAdd r i) - w (Fin.natAdd r i)

theorem liftVector_eq (H : Seed q r d) (hh : Tensor.Difference.coversAll H)
    {a : ℕ} (hq : q = 2^a) (ha : 0 < a) (y : Vec q d) :
    liftVector H y ᵥ* Matrix.of H = y := by
  let A := Recycle.rows (signed H)
  have hi : A * Tensor.Frame.Pivot.compute A d = 1 := by
    apply Tensor.Frame.Pivot.right_inverse A hq ha
    unfold A
    rw [Equiv.symm_apply_apply]
    exact covers H hh
  let w := Tensor.Frame.Pivot.compute A d *ᵥ y
  have he : A *ᵥ w = y := by unfold w; rw [Matrix.mulVec_mulVec,hi,one_mulVec]
  refine Eq.trans ?_ he
  funext j
  change ∑ i : Fin r, (w (Fin.castAdd r i) - w (Fin.natAdd r i)) * H i j =
    ∑ i : Fin (r+r), signed H i j * w i
  rw [Fin.sum_univ_add]
  simp only [signed,Fin.addCases_left,Fin.addCases_right,Pi.neg_apply,neg_mul,mul_add,mul_neg,
    Finset.sum_add_distrib,Finset.sum_neg_distrib,sub_eq_add_neg,mul_comm]

end Elimination

def extend (H : HSeed k) (y : Reduced k) : Body k :=
  fun i ↦ if h : i.val < rows k then liftVector H y ⟨i.val,h⟩ else 0

theorem extend_eq (H : HSeed k) (hh : Tensor.Difference.coversAll H) (y : Reduced k) :
    compress (index k) H (extend k H y) = y := by
  have he : extend k H y ∘ index k = liftVector H y := by
    funext i
    change (if h : i.val < rows k then liftVector H y ⟨i.val,h⟩ else 0) = _
    rw [dite_eq_left i.isLt]
  change (extend k H y ∘ index k) ᵥ* Matrix.of H = y
  rw [he]
  exact liftVector_eq H hh (a := scale k ^ 2) (by unfold modulus; rfl)
    (by unfold scale; positivity) y

def sections : Sections k := fun H Y ↦
  (Matrix.of (fun i ↦ extend k H (Y.1 i)),extend k H Y.2)

theorem sections_good : Good k (sections k) := by
  intro H hh Y
  exact Prod.ext (Matrix.ext fun i j ↦ congrFun (extend_eq k H hh (Y.1 i)) j)
    (extend_eq k H hh Y.2)

theorem rebuild_eq (H : HSeed k) (hh : Tensor.Difference.coversAll H)
    (A : Block k) (b : Reduced k) (X : Batch k) :
    project k H (rebuild k (sections k) (pack k H A b) X) = (A,b) :=
  projects (project k H) (sections k H) (sections_good k H hh) _ X

theorem concrete_transfer (P : ∀ j, Probe j) (A : ∀ j, Algorithm j)
    (h : negligible (fun j ↦ ENNReal.ofReal
      (successOn j (solve j (sections j) (P j) (A j)) ($ᵗ Columns j)))) :
    negligible (fun j ↦ ENNReal.ofReal (success j (P j) (A j))) :=
  solver_transfer sections sections_good P A h

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift
