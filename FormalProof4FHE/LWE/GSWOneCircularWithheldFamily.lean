import FormalProof4FHE.LWE.GSWOneCircularWithheld

/-! # Equivalence with average prediction bias from a single punctured transcript -/

open OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Prediction
open GSWSampling GSWStoredSecurityView GSWSelfKey

variable {q n : ℕ} [NeZero q] (g : GSWGadget.Parameters q) (p : ℕ)
  (χ : ProbComp (ZMod q)) (D : Observer g n p)

local notation "M" => errorCount g n p
local notation "Batch" => BatchTranscript (ZMod q) n M

def singleton (i : Fin n) (b : Bool) : Bits n := fun j ↦ if j = i then b else false

theorem stamp_update (s : Bits n) (i : Fin n) (b : Bool) :
    stamp g p (Function.update s i b) =
      stamp g p (Function.update s i false) + stamp g p (singleton i b) := by
  have h : jointMessages (p := p) g (Function.update s i b) =
      jointMessages g (Function.update s i false) + jointMessages g (singleton i b) := by
    funext j
    rw [Pi.add_apply]
    refine Fin.addCases (fun t ↦ ?_) (fun t ↦ ?_) j
    · simp [jointMessages]
    · simp only [jointMessages, Fin.addCases_right, selfKeyMessages]
      by_cases ht : (selfKeyPosition n g.levels t).1 = i
      · simp [singleton, binaryEmbed, ht]
      · simp [singleton, binaryEmbed, ht]
  unfold stamp
  rw [h]
  apply Prod.ext
  · ext j t
    simp only [Prod.fst_add, Matrix.add_apply, maskShift, Pi.add_apply, add_mul]
    split <;> simp
  · funext j
    simp only [Prod.snd_add, Pi.add_apply, bodyShift, add_mul]
    split <;> simp

def punctured (i : Fin n) : ProbComp (Bool × Batch) := do
  let x ← Pair.instanceDraw n M χ
  let r ← $ᵗ Bits n
  let z := Function.update (mix i.val x.1 r) i false
  return (x.1 i, x.2 + stamp g p z)

def insert (i : Fin n) (X : Batch) (b : Bool) := storeTranscript g (X + stamp g p (singleton i b))

theorem public_offers (i : Fin n) :
    withheld g p χ i = (fun x ↦ (x.1, insert g p i x.2)) <$> punctured g p χ i := by
  simp only [withheld, source, punctured, map_eq_bind_pure_comp, Function.comp_def,
    bind_assoc, pure_bind]
  congr 1
  funext x
  congr 1
  funext r
  congr 2
  funext b
  unfold offer view insert
  rw [stamp_update, add_assoc]

variable [NeZero n]

def predict : ProbComp Bool := do
  let i ← $ᵗ Fin n
  BinaryGuessCheck.game (punctured g p χ i) true
    (fun b X ↦ D (insert g p i X b))

noncomputable def biasAbs := |(Pr[= true | predict g p χ D]).toReal - 1/2|

theorem average : |totalBias g p χ D| = n * biasAbs g p χ D := by
  have h (i : Fin n) : BinaryGuessCheck.game (withheld g p χ i) true (check D) =
      BinaryGuessCheck.game (punctured g p χ i) true (fun b X ↦ D (insert g p i X b)) := by
    rw [public_offers]
    simp [BinaryGuessCheck.game, BinaryGuessCheck.tester, check, monad_norm]
  unfold totalBias biasAbs predict
  simp_rw [h]
  rw [BlockBinary.probOutput_bind_uniform_fintype_toReal, Fintype.card_fin,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  rw [← abs_of_pos hn, ← abs_mul, abs_of_pos hn, mul_sub, mul_div_cancel₀ _ hn.ne']

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

local instance dim_ne (k : ℕ) : NeZero (dimension k) := ⟨by have := dimension_ge k; omega⟩

variable (A : ∀ k, ViewObserver k)

noncomputable def independentCost (k : ℕ) :=
  LearningWithErrors.realAdvantage (binary (dimension k) (count k) (narrow k))
    (NoiseFlooding.reduction (fresh k) (observer (native k) (publicSamples k) (A k)))

theorem circular_iff_prediction
    (hi : negligible (fun k ↦ ENNReal.ofReal (independentCost A k)))
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroCost A k))) :
    negligible (fun k ↦ ENNReal.ofReal
      (advantage (native k) (dimension k) (publicSamples k) (fresh k) (A k))) ↔
    negligible (fun k ↦ ENNReal.ofReal
      (biasAbs (native k) (publicSamples k) (fresh k) (A k))) := by
  have h₁ := Restriction.wide_negligible (r := dimension)
    (fun k ↦ observer (native k) (publicSamples k) (A k)) hi
  have h₂ := Restriction.wide_negligible (r := dimension)
    (fun k ↦ liftObserver (native k) (dimension k) (publicSamples k) (A k)) hz
  constructor
  · intro ha
    refine negligible_of_le ?_ (negligible_ofReal_add ha (negligible_ofReal_add h₂ h₁))
    intro k
    apply ENNReal.ofReal_le_ofReal
    refine le_trans ?_ (bias_le_circular _ _ _ (A k))
    rw [average]
    exact le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast (NeZero.pos (dimension k) : 1 ≤ dimension k))
  · intro hp
    let P : Polynomial ℕ := 2 * (Polynomial.X + 1) ^ 5
    have he (k : ℕ) : P.eval k = dimension k := by
      simp [P, dimension, RecursiveFeatureBootstrapParameters.dimension,
        RecursiveFeaturePublicKeyParameters.dimension, binaryDimension, scale]
    have hm : negligible (fun k ↦ ENNReal.ofReal
        |totalBias (native k) (publicSamples k) (fresh k) (A k)|) := by
      simpa only [he, average, ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ENNReal.ofReal_natCast] using negligible_polynomial_mul hp P
    refine negligible_of_le ?_ (negligible_ofReal_add (negligible_ofReal_add hm h₁) h₂)
    intro k
    exact ENNReal.ofReal_le_ofReal (circular_le_bias _ _ _ (A k))

end FormalProof4FHE.LWE.GSWOneCircular.Prediction
