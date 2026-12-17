import FormalProof4FHE.LWE.GSWOneCircularTangentFair

/-! # Full-dimensional binary LWE tests with bounded fair-bit preprocessing -/

open Matrix OracleComp
open scoped FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Fair
open BoundedUniform Recycle Restriction Security RecursiveQuadraticParameters
  GSWQuadraticPreimageParameters GSWStoredSecurityView GSWSelfKey

variable (k : ℕ)
local notation "N" => Nat.choose (dimension k) 2
local notation "Q" => modulus k
local notation "d" => dimension k
local notation "Input" => BatchTranscript (ZMod Q) d N
local notation "View" => StoredView (native k) d (publicSamples k)
local notation "E" => Slot.full k

def residueEquiv : Fin (2^(scale k ^ 2)) ≃ ZMod Q :=
  (finCongr (by unfold modulus; rfl)).trans (ZMod.finEquiv Q).toEquiv

def residue := residueEquiv k <$> drawBits (scale k ^ 2)

theorem residue_law : evalDist (residue k) = evalDist ($ᵗ ZMod Q) := by
  rw [residue, evalDist_map, evalDist_drawBits, ← evalDist_map]
  exact evalDist_map_bijective_uniform_cross _ _ (residueEquiv k).bijective

def vector := ProbComp.sampleIID d (residue k)

theorem vector_law : evalDist (vector k) = evalDist ($ᵗ Vec Q d) :=
  uniform_iid (residue_law k) d

theorem vector_bound : CoinBound (vector k) (d * scale k ^ 2) :=
  iid (coinBound_map _ (coinBound_drawBits _)) _

def translated (X : Input) (w : Vec Q d) : Input :=
  let b : Fin (d-d) → Bool := fun _ ↦ false
  let B : Masks Q (d-d) N := 0
  let g := guess E 0 (join E Bool (fun _ ↦ false,b)) w
  (masks E (X.1,B) + slope (cutoff k) g,
    X.2 + vecMul (binaryEmbed b) B + outer (cutoff k) g)

def sharedInput (X : Input) : ProbComp View := do
  let w ← vector k
  realInput k (translated k X w)

theorem shared_law (D : ViewObserver k) (X : Input) :
    evalDist (sharedInput k X >>= D) =
      evalDist (Tangent.test (cutoff k) E (Calls.compiled k D) 0 X) := by
  have hb (b : Fin (d-d) → Bool) : b = fun _ ↦ false := by
    funext i
    have := i.isLt
    omega
  have hm (A : Masks Q (d-d) N) : A = 0 := by
    funext i
    have := i.isLt
    omega
  unfold sharedInput Tangent.test Prefix.padWith
  rw [unique_bind _ _ hb, unique_bind _ _ hm, bind_assoc]
  rw [evalDist_bind, vector_law, ← evalDist_bind]
  exact evalDist_bind_congr' _ fun w ↦ real_law k D (translated k X w)

noncomputable def total : Polynomial ℕ :=
  2 * (Polynomial.X+1)^5 * (Polynomial.X+1)^2 + budget

theorem total_eval : total.eval k = d * scale k ^ 2 + budget.eval k := by
  simp [total, dimension, RecursiveFeatureBootstrapParameters.dimension,
    RecursiveFeaturePublicKeyParameters.dimension, binaryDimension, scale]

theorem shared_bound (X : Input) : CoinBound (sharedInput k X) (total.eval k) := by
  rw [total_eval]
  exact coinBound_bind (vector_bound k) fun w ↦ real_bound k (translated k X w)

theorem same {q n m : ℕ} [NeZero q] (χ : ProbComp (ZMod q))
    (A B : BatchTranscript (ZMod q) n m → ProbComp Bool)
    (h : ∀ X, evalDist (A X) = evalDist (B X)) :
    LearningWithErrors.realAdvantage (binary n m χ) A =
      LearningWithErrors.realAdvantage (binary n m χ) B := by
  have he (P : ProbComp (BatchTranscript (ZMod q) n m)) :
      evalDist (P >>= A) = evalDist (P >>= B) := evalDist_bind_congr' _ h
  simp only [advantage_eq_boolDistAdvantage, ProbComp.boolDistAdvantage,
    LearningWithErrors.realExperiment, LearningWithErrors.randomExperiment]
  rw [probOutput_congr rfl (he (LearningWithErrors.distr _)),
    probOutput_congr rfl (he (LearningWithErrors.uniformDistr _))]

variable (D : ∀ j, ViewObserver j)

noncomputable def plainCost := LearningWithErrors.realAdvantage
  (binary d (count k) (narrow k)) (fun X ↦ zeroInput k X >>= D k)

noncomputable def sharedCost := LearningWithErrors.realAdvantage
  (binary d N (narrow k)) (fun X ↦ sharedInput k X >>= D k)

theorem plain_eq : plainCost k D = zeroCost D k :=
  same (narrow k) _ _ (zero_law k (D k))

theorem shared_eq : sharedCost k D = scaleCost Slot.full D (fun _ ↦ 0) k :=
  same (narrow k) _ _ (shared_law k (D k))

theorem circular_iff
    (hz : negligible (fun j ↦ ENNReal.ofReal (plainCost j D)))
    (hb : negligible (fun j ↦ ENNReal.ofReal (sharedCost j D))) :
    negligible (fun j ↦ ENNReal.ofReal (advantage (native j) (dimension j)
      (publicSamples j) (fresh j) (D j))) ↔
    negligible (fun j ↦ ENNReal.ofReal (scaleGap Slot.full D (fun _ ↦ 0) j)) := by
  simp_rw [plain_eq] at hz
  simp_rw [shared_eq] at hb
  exact circular_iff_full D hz hb

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Fair
