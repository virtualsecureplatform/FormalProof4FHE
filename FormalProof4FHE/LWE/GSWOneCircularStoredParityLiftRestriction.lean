import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftHelpers

/-! # Testing a partial secret assignment using a translation of ordinary LWE -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open scoped Classical

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "K" => real (native k) N (publicSamples k) (fresh k)
local notation "U" => ideal (native k) N (publicSamples k)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)

open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit (Hard Builds)
local notation "AType" => Mask k
local notation "Z" => zero (native k) N (publicSamples k) (fresh k)
local notation "noise" => ProbComp.sampleIID M (fresh k)

def keep (I s : Secret k) : Secret k := fun i ↦ I i && s i

def rowsOn (I : Secret k) (A : AType) : AType :=
  Matrix.of fun i ↦ if I i then A i else 0

theorem restrict_mul (I s : Secret k) (A : AType) :
    binaryEmbed s ᵥ* rowsOn k I A = binaryEmbed (keep k I s) ᵥ* A := by
  funext j
  unfold vecMul dotProduct
  apply Finset.sum_congr rfl
  intro i _
  cases h : I i <;> simp [rowsOn,keep,binaryEmbed,h]

def shift (I t : Secret k) (A : AType) : Batch k :=
  (-(rowsOn k I A), -(binaryEmbed (keep k I t) ᵥ* A))

noncomputable def mean (D : Batch k → ℝ) := expectation ($ᵗ Batch k) D

theorem product (D : Batch k → ℝ) :
    mean k D = expectation ($ᵗ AType) (fun A ↦ expectation ($ᵗ Body k) fun b ↦ D (A,b)) := by
  rw [mean,expectation_congr_evalDist
    (FiniteProduct.evalDist_independent_uniform_product (first := Mask k) (second := Body k)).symm]
  simp only [Span.bind_E,expectation_pure]

noncomputable def atSecret (D : Batch k → ℝ) (s : Secret k) (e : Body k) :=
  expectation ($ᵗ AType) fun A ↦ D (A,binaryEmbed s ᵥ* A + e)

theorem restrict_law (D : Batch k → ℝ) (I t s : Secret k) (e : Body k) :
    (expectation ($ᵗ AType) fun B ↦
      atSecret k (fun X ↦ D (X + shift k I t B)) s e) =
      if keep k I s = keep k I t then atSecret k D s e else mean k D := by
  let R := fun (A B : AType) ↦ D (A,
    binaryEmbed (keep k I s) ᵥ* B - binaryEmbed (keep k I t) ᵥ* B +
      (binaryEmbed s ᵥ* A + e))
  have he (B : AType) : atSecret k (fun X ↦ D (X + shift k I t B)) s e =
      expectation ($ᵗ AType) (fun A ↦ R A B) := by
    rw [atSecret,SquaredBias.expectation_uniform_eq_sum_div,
      SquaredBias.expectation_uniform_eq_sum_div]
    refine congrArg (fun x : ℝ ↦ x / _) ?_
    symm
    refine Fintype.sum_equiv (Equiv.addRight (rowsOn k I B)) _ _ fun A ↦ ?_
    simp only [R,Equiv.coe_addRight,shift,Prod.mk_add_mk,vecMul_add,restrict_mul,
      add_neg_cancel_right]
    congr 2
    abel
  simp_rw [he]
  rw [Public.swap]
  split
  next h =>
    simp only [R,h,sub_self,zero_add,expectation_const,atSecret]
  next h =>
    rw [product]
    apply congrArg (expectation _)
    funext A
    rw [SquaredBias.expectation_uniform_eq_sum_div,SquaredBias.expectation_uniform_eq_sum_div,
      ← Fintype.expect_eq_sum_div_card,← Fintype.expect_eq_sum_div_card]
    exact Public.uniform_difference _ _ h _ (fun b ↦ D (A,b))

noncomputable def advantageAt (D : Batch k → ℝ) (z : Batch k) :=
  expectation (source k) (fun x ↦ D (x.2 + z)) - mean k D

noncomputable def bias (D : Batch k → ℝ) (I t : Secret k) :=
  expectation (source k) fun x ↦ if keep k I x.1 = keep k I t then
    D x.2 - mean k D else 0

theorem average_shift (D : Batch k → ℝ) (I t : Secret k) :
    bias k D I t = expectation ($ᵗ AType) (fun B ↦ advantageAt k D (shift k I t B)) := by
  have he (F : Sample k → ℝ) : expectation (source k) F =
      expectation ($ᵗ Secret k) fun s ↦ expectation noise fun e ↦
        atSecret k (fun X ↦ F (s,X)) s e := by
    simp only [source,Pair.instanceDraw,Span.bind_E,expectation_pure,atSecret]
    apply congrArg (expectation _)
    funext s
    rw [Public.swap]
  have hc (F : Sample k → ℝ) : expectation (source k) F - mean k D =
      expectation (source k) (fun x ↦ F x - mean k D) := by
    rw [SquaredBias.expectation_sub,expectation_const]
  simp only [bias,advantageAt,hc]
  simp only [he]
  conv_rhs => rw [Public.swap]
  apply congrArg (expectation _)
  funext s
  conv_rhs => rw [Public.swap]
  apply congrArg (expectation _)
  funext e
  have h := restrict_law k (fun X ↦ D X - mean k D) I t s e
  have hz : mean k (fun X ↦ D X - mean k D) = 0 := by
    rw [mean,SquaredBias.expectation_sub,expectation_const]; exact sub_self _
  rw [h,hz]
  split
  · rfl
  · simp only [atSecret,expectation_const]

theorem bounded {X : Type} [Fintype X] (p : ProbComp X) (F : X → ℝ)
    {ε : ℝ} (h : ∀ x, |F x| ≤ ε) : |expectation p F| ≤ ε := by
  rw [abs_le]
  constructor
  · rw [← expectation_const p (-ε)]
    exact Span.mono_E _ fun x ↦ (abs_le.mp (h x)).1
  rw [← expectation_const p ε]
  exact Span.mono_E _ fun x ↦ (abs_le.mp (h x)).2

theorem restrict_bound (D : Batch k → ℝ) (I t : Secret k) {ε : ℝ}
    (h : ∀ z, |advantageAt k D z| ≤ ε) :
    |bias k D I t| ≤ ε := by
  rw [average_shift]
  exact bounded _ _ fun _ ↦ h _

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage
