import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedAffine

/-! # Separating dependence on the encrypted message from the SIS verification rule -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine.Rigidity.Public.Rows.Projection
open LeftoverHash LatticeCrypto
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public.Rows (Mask narrowBox)
open TFHE.NoiseBounds
open scoped Classical
variable (k : ℕ)

local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "pub" => publicSamples k
local notation "E" => wideRadius k
local notation "row" => publicColumn (native k) (n := N) (p := pub)
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "V" => Fin N → R

open Sum (inl inr)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic (Has BatchSize)
open IntervalCover.Circuit.Gates.Validation (residue residueCost)
open GSWQuadraticPreimageGSW
local notation "W" => width k
local notation "Q" => StoredParity.signal (native k) pub
local notation "col" => Fin.natAdd (publicSamples k)

abbrev LinearPart := Matrix (Index k) (Fin N) R

def plant (L : LinearPart k) (c : Products k) (s : Secret k) : Products k :=
  L *ᵥ binaryEmbed s + c

def shift (L : LinearPart k) (c : Products k) : Batch k :=
  ((gadgetBlock k * L).transpose,gadgetBlock k *ᵥ c)

theorem affine_phase (L : LinearPart k) (c : Products k) (s : Secret k) :
    gadgetBlock k *ᵥ plant k L c s = (Correction.Affine.applyShift k (shift k L c) s).2 := by
  simp only [plant,Correction.Affine.applyShift,shift,mulVec_add,mulVec_mulVec,vecMul_transpose]

/-- For message t, the body coordinate carries tᵢ and each mask coordinate
carries tᵢsⱼ. The sign and digit weights are already in gadgetBlock. -/
def message (t s : Secret k) : Products k :=
  fun i ↦ if t i.1 && Fin.cases true s i.2 then 1 else 0

def coeff (t : Secret k) : LinearPart k := fun i ↦
  Fin.cases 0 (fun j ↦ Pi.single j (binaryEmbed t i.1)) i.2

def offset (t : Secret k) : Products k := fun i ↦ if i.2 = 0 then binaryEmbed t i.1 else 0

theorem fixed_message (t s : Secret k) :
    message k t s = plant k (coeff k t) (offset k t) s := by
  funext i
  rcases i with ⟨u,v⟩
  cases v using Fin.cases with
  | zero => simp [message,plant,coeff,offset,mulVec,binaryEmbed]
  | succ j =>
    change _ = coeff k t (u,j.succ) ⬝ᵥ binaryEmbed s + offset k t (u,j.succ)
    cases ht : t u <;> cases hs : s j <;>
      simp [message,coeff,offset,single_dotProduct,binaryEmbed,ht,hs]

noncomputable def independent (G : Algorithm k) (μ : ProbComp (Secret k)) :=
  expectation μ fun t ↦ attempt k G (fun s ↦ gadgetBlock k *ᵥ message k t s)

theorem independent_secure (hl : Hard dimension) (B : Polynomial ℕ) (G : ∀ j, Algorithm j)
    (hg : ∀ j, FitsAll j (G j) (B.eval j)) (μ : ∀ j, ProbComp (Secret j)) :
    negligible (fun j ↦ ENNReal.ofReal (independent j (G j) (μ j))) := by
  obtain ⟨ε,he,hu⟩ := affine_bound hl B G hg
  refine negligible_of_eventuallyLE ?_ he
  filter_upwards [Filter.eventually_ge_atTop 3] with j hj
  apply ENNReal.ofReal_le_ofReal
  unfold independent
  conv_rhs => rw [← expectation_const (μ j) (ε j)]
  apply Span.mono_E
  intro t
  simp_rw [fixed_message,affine_phase]
  exact hu j hj _

noncomputable def gap (G : Algorithm k) (μ : ProbComp (Secret k)) :=
  |attempt k G (fun s ↦ gadgetBlock k *ᵥ message k s s) - independent k G μ|

def Stable (μ : ∀ j, ProbComp (Secret j)) :=
  ∀ (B : Polynomial ℕ) (G : ∀ j, Algorithm j), (∀ j, FitsAll j (G j) (B.eval j)) →
    negligible (fun j ↦ ENNReal.ofReal (gap j (G j) (μ j)))

theorem circular_iff_stable (hl : Hard dimension) (μ : ∀ j, ProbComp (Secret j)) :
    Circular ↔ Stable μ := by
  rw [circular_iff_matrix hl]
  constructor
  · intro h B G hg
    refine negligible_of_le ?_ (negligible_ofReal_add (h B G hg) (independent_secure hl B G hg μ))
    intro j
    apply ENNReal.ofReal_le_ofReal
    change |attempt j (G j) (fun s ↦ gadgetBlock j *ᵥ product j s) - independent j (G j) (μ j)| ≤ _
    rw [← genuine]
    have ha : 0 ≤ success j (G j) := by
      unfold success expectation
      exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (by dsimp only; split <;> norm_num)
    have hb : 0 ≤ independent j (G j) (μ j) := by
      unfold independent attempt expectation
      apply Finset.sum_nonneg
      intro x _
      apply mul_nonneg ENNReal.toReal_nonneg
      exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (by dsimp only; split <;> norm_num)
    exact abs_sub_le_iff.mpr ⟨by linarith,by linarith⟩
  intro h B G hg
  refine negligible_of_le ?_ (negligible_ofReal_add (h B G hg) (independent_secure hl B G hg μ))
  intro j
  apply ENNReal.ofReal_le_ofReal
  rw [genuine]
  exact sub_le_iff_le_add.mp (le_abs_self _)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
