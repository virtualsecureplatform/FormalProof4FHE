import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountRadixPlantGates

/-! # Computational binding of a rounded public prefix -/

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
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "err" => ProbComp.sampleIID M (fresh k)
local notation "sig" => signal (native k) (publicSamples k)
attribute [local instance] response_dim
open Correction.Affine.Rigidity.Public.Rows.Projection
open Correction.Affine.Rigidity.Public (swap)
open GSWMixedStoredView TFHE.NoiseBounds
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open IntervalCover.Circuit.Gates.Elimination
open LeftoverHash

variable (f : Guess k) (s : Secret k) (A : Table k) (b : Body k) (W : Columns k)
variable (P : Polynomial ℕ)

noncomputable def plantedRisk :=
  twoRate k 0 (onPlant k f s A b) (fun _ ↦ s)

theorem risk_small (hl : Hard depth) (F : ∀ j, Guess j)
    (hf : ∀ j, Fits j (F j) (P.eval j)) (S : ∀ j, Secret j)
    (X : ∀ j, Table j) (e : ∀ j, Body j) :
    negligible (fun j ↦ ENNReal.ofReal (plantedRisk j (F j) (S j) (X j) (e j))) :=
  two_secure (feedPoly+P) hl (fun _ ↦ 0) _ _
    (fun j ↦ plant_gates j (F j) (S j) (X j) (e j) P (hf j))
    (fun j i ↦ (Builds.constant _ (S j i)).budget (Nat.zero_le _))

theorem risk_max :
    ∃ (t : Secret k) (X : Table k) (e : Body k), ∀ u Y d,
      plantedRisk k f u Y d ≤ plantedRisk k f t X e := by
  obtain ⟨⟨t,X,e⟩,_,h⟩ := Finset.exists_max_image Finset.univ
    (fun p : Secret k × Table k × Body k ↦ plantedRisk k f p.1 p.2.1 p.2.2)
    Finset.univ_nonempty
  exact ⟨t,X,e,fun u Y d ↦ h (u,Y,d) (Finset.mem_univ _)⟩

def publicCheck := passes k A (actual k s A b) (onActual k f s A b)

theorem false_positive (hk : 2 * checkRadius k ≤ Approx.tolerance k) (he : b ∈ support err) :
    expectation ($ᵗ Columns k) (fun V ↦ if publicCheck k f s (plant k A V) b ∧
      onPlant k f s A b V ≠ s then (1:ℝ) else 0) ≤ plantedRisk k f s A b := by
  apply Span.mono_E
  intro V
  split
  next h =>
    have ht := planted_near k s A b V hk he (onPlant k f s A b V) h.2 h.1
    rw [← zero_pair] at ht
    rw [ite_eq_left ((nearHit_iff k s 0 V _).mpr ht)]
  split <;> norm_num

noncomputable def checkRate :=
  expectation ($ᵗ Secret k) fun t ↦ expectation err fun e ↦
    expectation ($ᵗ AType) fun X ↦ if publicCheck k f t X e then (1:ℝ) else 0

noncomputable def recoverRate :=
  expectation ($ᵗ Secret k) fun t ↦ expectation err fun e ↦
    expectation ($ᵗ AType) fun X ↦ if onActual k f t X e = t then (1:ℝ) else 0

theorem recover_eq (F : ∀ j, Guess j) : recoverRate k (F k) = wins k (F k) := by
  rw [← native_linear k F,linear_average,recoverRate]
  apply congrArg (expectation _)
  funext t
  rw [swap err]
  simp only [linearAt,onActual,actual,put_save]
  rfl

theorem prefix_mono {Y : Type} [Fintype Y] (μ : ProbComp Y) {U V : Y → ℝ}
    (h : ∀ y ∈ support μ, U y ≤ V y) : expectation μ U ≤ expectation μ V := by
  unfold expectation
  refine Finset.sum_le_sum fun y _ ↦ ?_
  by_cases hy : y ∈ support μ
  · exact mul_le_mul_of_nonneg_left (h y hy) ENNReal.toReal_nonneg
  simp [probOutput_eq_zero_of_not_mem_support hy]

theorem recover_le_check : recoverRate k f ≤ checkRate k f := by
  apply Span.mono_E
  intro t
  apply prefix_mono
  intro e he
  apply Span.mono_E
  intro X
  split
  next h =>
    unfold publicCheck
    rw [h,ite_eq_left (true_pass k t X e he)]
  split <;> norm_num

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
