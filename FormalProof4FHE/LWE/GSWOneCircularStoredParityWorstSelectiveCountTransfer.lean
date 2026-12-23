import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountGates

/-! # Selective compression with binary coefficients preserves fresh recovery -/

open OracleComp Matrix FormalProof4FHE.LWE
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Triangle.FreeMask.Extract (size shift binary_cost)
open FormalProof4FHE.BlockBinary
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Lossy (check noise small flood)

variable (k : ℕ)
local notation "N" => dimension k
local notation "D" => size k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "AType" => Table k
local notation "HType" => Matrix (Fin D) (Fin M) R
local notation "CType" => Matrix (Fin N) (Fin D) R
local notation "MP" => matrixMaskProblem N D M (narrow k)
local notation "Z" => matrixErrorSampler N M (narrow k)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
variable (I : Fin (count k) → Bool) (f : Guess k)


open Correction.Affine.Lossy.Gates
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic


local notation "U" => Fin D → Bool
local notation "V" => Fin M → R
local notation "bs" => Fin N → Fin D → Bool
local notation "err" => ProbComp.sampleIID M (narrow k)
variable (F : Secret k → Guess k)

def beforeFlood := do
  let H ← $ᵗ HType
  let C ← seeds k
  let E ← Z
  indexedDriver k I F (H,embedRows k C * H + E)

def compressed := do
  let H ← $ᵗ HType
  let C ← seeds k
  let E ← Z
  let B ← $ᵗ AType
  let s ← $ᵗ Secret k
  Affine.Lossy.check k (F s) s (mix k I (embedRows k C * H + E) B)
    (joinBody k I ((binaryEmbed s ᵥ* embedRows k C) ᵥ* H) (binaryEmbed s ᵥ* B))

theorem start : evalDist (hybrid k I F 0) = evalDist (beforeFlood k I F) := by
  refine evalDist_bind_congr' ($ᵗ HType) fun H ↦ ?_
  have h := evalDist_bind (masks k 0 H) (fun A ↦ indexedDriver k I F (H,A))
  rw [← all_real,← evalDist_bind] at h
  simpa only [bind_assoc,pure_bind] using h

theorem finish : evalDist (hybrid k I F N) =
    evalDist (LearningWithErrors.randomExperiment MP (indexedDriver k I F)) := by
  simp only [LearningWithErrors.randomExperiment,LearningWithErrors.uniformDistr,
    matrixMaskProblem,hybrid,bind_assoc,pure_bind]
  refine evalDist_bind_congr' _ fun H ↦ ?_
  rw [evalDist_bind,all_uniform,← evalDist_bind]

theorem absorb :
    tvDist (beforeFlood k I F) (compressed k I F) ≤ noise k := by
  simp only [beforeFlood,compressed,indexedDriver,vec_mix,vecMul_add,vecMul_vecMul]
  apply tvDist_bind_left_le_const'
  intro H
  apply tvDist_bind_left_le_const'
  intro C
  apply tvDist_bind_left_le_const
  intro E he
  apply tvDist_bind_left_le_const'
  intro B
  apply tvDist_bind_left_le_const'
  intro s
  let u := binaryEmbed s ᵥ* (embedRows k C * H)
  let v := binaryEmbed s ᵥ* B
  let w := binaryEmbed s ᵥ* E
  have hi : joinBody k I (u+w) v = joinBody k I u v + joinBody k I w 0 := by
    funext j
    cases h : I j <;> simp [joinBody,h]
  rw [hi]
  refine flood (wideRadius k) (retries k) _ _ _ ?_
    (fun y ↦ pure (decide (F s (save (mix k I (embedRows k C * H + E) B,
      y + signal (native k) (publicSamples k) s)) = s)))
  intro j
  cases h : I j
  · simp only [joinBody,h,Bool.false_eq_true,ite_false,Pi.zero_apply]
    simpa using (TFHE.NoiseBounds.centeredRepr_natCast_natAbs_le (q := modulus k) 0).trans
      (Nat.zero_le (N * narrowPrecision k))
  simpa [joinBody,h,w] using small k s E he j



open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)

noncomputable def compressedRate (P : Secret k → Table k) :=
  Pr[= true | compressed k I (adjust k f P)].toReal

theorem finite_bound (G : ∀ j, Guess j) (P : Secret k → Table k) :
    ∃ i, |wins k (G k) - compressedRate k I (G k) P| ≤
      (N:ℝ)*rowGap k I (adjust k (G k) P) i + noise k := by
  let Y := adjust k (G k) P
  obtain ⟨i,hi⟩ := largest k I Y
  refine ⟨i,?_⟩
  unfold chanceAt at hi
  rw [probOutput_congr rfl (finish k I Y),probOutput_congr rfl (start k I Y)] at hi
  unfold Y at hi
  rw [probOutput_congr rfl (adjust_random k I (G k) P),Affine.Lossy.random k G] at hi
  exact (abs_sub_le _ _ _).trans (add_le_add hi
    ((abs_probOutput_toReal_sub_le_tvDist _ _).trans (absorb k I Y)))

theorem transfer (hl : Hard size) (B : Polynomial ℕ) (J : ∀ j, Fin (count j) → Bool)
    (F : ∀ j, Guess j) (hf : ∀ j, Fits j (F j) (B.eval j))
    (L : ∀ j, Secret j → Table j) :
    negligible (fun j ↦ ENNReal.ofReal (|wins j (F j) - compressedRate j (J j) (F j) (L j)|)) := by
  have hg (j : ℕ) (s : Secret j) :
      Fits j (adjust j (F j) (L j) s) ((queryPoly B).eval j) := by
    intro i
    rw [query_eval]
    exact (translate (native j) (publicSamples j) (show modulus j = 2^width j by
      unfold modulus; rfl) (fun x ↦ F j x i) (hf j i)
      (-(L j s),-(binaryEmbed s ᵥ* L j s))).budget (Nat.le_succ _)
  choose i hi using fun j ↦ finite_bound j (J j) F (L j)
  have hh := discharge hl (queryPoly B)
    (fun j ↦ test j (J j) (adjust j (F j) (L j)) (i j))
    (fun j ↦ cost_bound j _ _ _ (hg j))
  have hu := Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle.scaled
    Affine.Lossy.poly hh
  refine negligible_of_le ?_ (negligible_ofReal_add hu Affine.Lossy.negligible_noise)
  intro j
  rw [Affine.Lossy.poly_eval]
  exact ENNReal.ofReal_le_ofReal (hi j)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
