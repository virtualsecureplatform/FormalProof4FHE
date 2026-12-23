import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveDiffuse

/-! # Independent fresh noise after freezing a subset of the columns -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Triangle.FreeMask.Extract (size shift binary_cost)
open FormalProof4FHE.BlockBinary
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public (swap)
open Correction.Affine.Rigidity.Public.Rows.Projection (raw)
open GSWMixedStoredView

variable (k : ℕ)
local notation "N" => dimension k
local notation "D" => size k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "AType" => Table k
local notation "HType" => Matrix (Fin D) (Fin M) R
local notation "CType" => Matrix (Fin N) (Fin D) R
local notation "Z" => matrixErrorSampler N M (narrow k)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
variable (I : Fin (count k) → Bool) (f : Guess k)


local notation "err" => ProbComp.sampleIID M (fresh k)

def exchange : Equiv.Perm (Body k × Body k) :=
  let g := fun p : Body k × Body k ↦ (joinBody k I p.1 p.2,joinBody k I p.2 p.1)
  have hi : Function.Involutive g := by
    rintro ⟨x,y⟩
    apply Prod.ext <;> funext j <;> cases hj : I j <;> simp [g,joinBody,hj]
  ⟨g,g,hi,hi⟩

theorem error_split (F : Body k → ℝ) :
    expectation err F =
      expectation err (fun x ↦ expectation err fun y ↦ F (joinBody k I x y)) := by
  have he (x y : Body k) : Pr[= x | err] * Pr[= y | err] =
      Pr[= joinBody k I x y | err] * Pr[= joinBody k I y x | err] := by
    simp only [ProbComp.sampleIID,FiniteProduct.probOutput_fin_mOfFn,← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    cases h : I j <;> simp [joinBody,h,mul_comm]
  conv_lhs =>
    arg 2
    change fun x ↦ F x
    ext x
    rw [← expectation_const err (F x)]
  unfold expectation
  simp_rw [Finset.mul_sum,← mul_assoc,← ENNReal.toReal_mul]
  rw [← Fintype.sum_prod_type',← Fintype.sum_prod_type']
  symm
  refine Fintype.sum_equiv (exchange k I) _ _ fun p ↦ ?_
  rw [he p.1 p.2]
  rfl

def freeze (A : AType) (b : Body k) : Guess k :=
  fun v ↦ f (save (fill k I A b (raw k v)))

theorem freeze_score (A : AType) (b : Body k) (s : Secret k) :
    score k (freeze k I f A b) s =
      expectation ($ᵗ AType) fun B ↦ expectation err fun e ↦
        if f (save (fill k I A b (B,binaryEmbed s ᵥ* B + e +
          signal (native k) (publicSamples k) s))) = s then (1:ℝ) else 0 := by
  rw [score,chance,← RandomCheck.indicator,expectation_map]
  simp only [fixedRealView,GSWBinaryRandomization.realView,Span.bind_E,expectation_pure,
    freeze,raw,readView_storeTranscript,add_right_comm (vecMul _ _) _ (signal _ _ _)]
  rfl

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective
