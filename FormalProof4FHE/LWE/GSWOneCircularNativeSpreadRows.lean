import FormalProof4FHE.LWE.GSWOneCircularNativeShortProjection
import FormalProof4FHE.LWE.GSWOneCircularNativeExtendSamples

/-! # Binary mask replacement and the cost of the shared response -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeSpread
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open NativeBias (iid_average uniform_average)
open NativeShort (price project mat)
open HelperEntropy (exchange)
open Amplify (swapE pure_flag)
open NativeExtend (medium)

/-! ## Replacing a public matrix using binary rows over a shared base -/

section

theorem independent {α β : Type} [Fintype α] [Fintype β] {r : ℕ}
    (μ : ProbComp α) (ν : ProbComp β) (f : (Fin r → α × β) → ℝ) :
    expectation (ProbComp.sampleIID r (Prod.mk <$> μ <*> ν)) f =
      expectation (ProbComp.sampleIID r μ) fun x ↦
        expectation (ProbComp.sampleIID r ν) fun y ↦ f (fun i ↦ (x i,y i)) := by
  unfold expectation
  simp only [Finset.mul_sum,← mul_assoc,← ENNReal.toReal_mul]
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv
    (Equiv.arrowProdEquivProdArrow (Fin r) (fun _ ↦ α) (fun _ ↦ β)) _ _ ?_
  intro a
  simp only [Equiv.arrowProdEquivProdArrow,Equiv.coe_fn_mk,ProbComp.sampleIID,
    FiniteProduct.probOutput_fin_mOfFn,probOutput_seq_map_prod_mk_eq_mul,Finset.prod_mul_distrib]

def turn (n d : ℕ) : (Fin n → Bits d) ≃ (Fin d → Bits n) :=
  ⟨fun C i j ↦ C j i,fun C i j ↦ C j i,fun _ ↦ rfl,fun _ ↦ rfl⟩

variable {n d m v : ℕ} [NeZero v]
local notation "V" => ZMod v
local notation "Hmat" => Matrix (Fin d) (Fin m) (ZMod v)
local notation "Mask" => Matrix (Fin n) (Fin m) (ZMod v)
local notation "Err" => Fin n → Fin m → ZMod v
local notation "Seed" => Fin d → Bits n
local notation "BitsD" => Fin n → Bits d
local notation "Coins" => Fin n → Bits d × (Fin m → ZMod v) × (Fin m → ZMod v)
local notation "noise" f:arg => ProbComp.sampleIID m f
local notation "matrixErr" f:arg => ProbComp.sampleIID n (ProbComp.sampleIID m f)

def matrix (C : Seed) (E : Err) (H : Hmat) : Mask := mat C * H + Matrix.of E

omit [NeZero v] in
theorem matrix_rows (C : BitsD) (E U : Err) (H : Hmat) :
    Matrix.of (fun j ↦ NativeBias.row H (C j,E j,U j)) = matrix (turn n d C) E H := by
  ext i j
  rfl

theorem columns (η : ProbComp V) (F : Mask → ℝ) (d : ℕ) :
    (expectation (ProbComp.sampleIID n (NativeBias.coins d m η))
      fun x ↦ 𝔼 H, F (Matrix.of (fun j ↦ NativeBias.row H (x j)))) =
      expectation (matrixErr η) fun E ↦ 𝔼 C : Fin d → Bits n, 𝔼 H, F (matrix C E H) := by
  have he : NativeBias.coins d m η = (Prod.mk <$> ($ᵗ Bits d) <*>
      (Prod.mk <$> noise η <*> ($ᵗ (Fin m → V)))) := by simp [NativeBias.coins,monad_norm]
  rw [he,independent]
  simp_rw [independent,matrix_rows,expectation_const]
  rw [expectation_congr_evalDist (FiniteProduct.evalDist_sampleIID_uniform _),
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card,exchange]
  exact Fintype.expect_equiv (turn n d) _ _ (fun _ ↦ rfl)

theorem mask_bound (η : ProbComp V) (F : Mask → Bool) {δ : ℝ}
    (hd : ∀ (j : Fin n) (x : Coins), LearningWithErrors.realAdvantage (binary d m η)
      (fun Y ↦ pure (F (Matrix.of (NativeBias.replace j x Y)))) ≤ δ) :
    |(𝔼 A, flag (F A = true)) -
      expectation (matrixErr η) (fun E ↦
        𝔼 C : Seed, 𝔼 H, flag (F (matrix C E H) = true))| ≤ n * δ := by
  rw [← columns η (fun A ↦ flag (F A = true)) d,
    ← Fintype.expect_equiv Matrix.of _ (fun A ↦ flag (F A = true)) (fun _ ↦ rfl)]
  exact NativeBias.transposed η (fun A ↦ F (Matrix.of A)) hd

end

/-! ## Fixed-secret cost of a binary LWE test -/

section

variable {n d m v : ℕ} [NeZero v]
local notation "V" => ZMod v
local notation "Hmat" => Matrix (Fin d) (Fin m) (ZMod v)
local notation "AUX" => Fin d → ZMod v
local notation "Samples" => BatchTranscript (ZMod v) d m
local notation "Test" => BatchTranscript (ZMod v) d m → Bool
local notation "noise" f:arg => ProbComp.sampleIID m f

noncomputable def fixed (η : ProbComp V) (F : Test) (z : AUX) :=
  𝔼 H : Hmat, expectation (noise η) fun e ↦ flag (F (H,z ᵥ* H + e) = true)

noncomputable def uniform (F : Test) := 𝔼 H : Hmat, 𝔼 y, flag (F (H,y) = true)

noncomputable def cost (η : ProbComp V) (F : Test) (z : AUX) :=
  |fixed η F z - uniform F|

theorem cost_le (η : ProbComp V) (F : Test) (z : AUX) : cost η F z ≤ 1 := by
  apply uniform_average
  intro H
  let a := 𝔼 y, flag (F (H,y) = true)
  have hlo : 0 ≤ a := Finset.expect_nonneg fun _ _ ↦ by unfold flag; split <;> simp
  have hhi : a ≤ 1 := Finset.expect_le Finset.univ_nonempty fun _ _ ↦ by
    unfold flag; split <;> simp
  refine le_trans (le_of_eq ?_) (iid_average (noise η)
    (fun e ↦ flag (F (H,z ᵥ* H + e) = true)) (fun _ ↦ a) (D := 1) ?_)
  · rw [expectation_const]
  · intro e _
    rw [abs_le]
    unfold flag
    split <;> constructor <;> linarith

theorem cost_nn (η : ProbComp V) (F : Test) (z : AUX) : 0 ≤ cost η F z := abs_nonneg _

theorem uniform_eq (F : Test) :
    score ($ᵗ Samples) (fun x ↦ pure (F x)) = uniform F := by
  simp only [score,PartialSearch.event,pure_flag,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card]
  rw [← Finset.univ_product_univ,Finset.expect_product]
  rfl

theorem cost_binary (η : ProbComp V) (F : Test) (u : Bits d) :
    cost η F (binaryEmbed u) =
      |score (Tangent.Twin.fixed η m u) (fun x ↦ pure (F x)) -
        score ($ᵗ Samples) (fun x ↦ pure (F x))| := by
  rw [uniform_eq]
  simp only [cost,fixed,score,Tangent.Twin.fixed,bind_assoc,PartialSearch.event,pure_flag,expectation_pure,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]

theorem advantage_le (η : ProbComp V) (F : Test) :
    LearningWithErrors.realAdvantage (binary d m η) (fun Y ↦ pure (F Y)) ≤
      𝔼 u, cost η F (binaryEmbed u) := by
  rw [← NativeBias.challenge]
  simp only [NativeBias.coins,NativeBias.row,Span.bind_E,expectation_const,expectation_pure,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  rw [Finset.expect_comm]
  have h := Finset.abs_expect_le Finset.univ
    (fun u ↦ fixed η F (binaryEmbed u) - uniform F)
  rw [Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty] at h
  exact h

def SmallCost (v d m w a : ℕ) [NeZero v] (η : ProbComp (ZMod v)) (δ : ℝ) :=
  ∀ F : BatchTranscript (ZMod v) d m → Bool,
    Builds (batch v d m w) {F} a → (𝔼 u, cost η F (binaryEmbed u)) ≤ δ

end

/-! ## Replacing the response while keeping the projected mask -/

section

variable {n d m v : ℕ} [NeZero v]
local notation "V" => ZMod v
local notation "AUX" => Fin d → ZMod v
local notation "Err" => Fin n → Fin m → ZMod v
local notation "Seed" => Fin d → Bits n
local notation "Samples" => BatchTranscript (ZMod v) d m
local notation "Test" => BatchTranscript (ZMod v) d m → Bool
local notation "words" => Bits n

local notation "Observer" => Matrix (Fin n) (Fin m) (ZMod v) → (Fin m → ZMod v) → Bool

def negBits (d : ℕ) : Bits d ≃ Bits d :=
  ⟨fun u i ↦ !(u i),fun u i ↦ !(u i),fun u ↦ by funext i; simp,fun u ↦ by funext i; simp⟩

omit [NeZero v] in
theorem compl (u : Bits d) : (binaryEmbed (negBits d u) : AUX) = 1 - binaryEmbed u := by
  funext i
  cases h : u i <;> simp [negBits,binaryEmbed,h]

def shifted (F : Test) (a : AUX) (Y : Samples) := F (Y.1,a ᵥ* Y.1 + Y.2)

theorem uniform_shift (F : Test) (a : AUX) : uniform (shifted F a) = uniform F := by
  apply Finset.expect_congr rfl
  intro H _
  exact Fintype.expect_equiv (Equiv.addLeft (a ᵥ* H)) _ _ (fun _ ↦ rfl)

theorem cost_shift (η : ProbComp V) (F : Test) (a b : AUX) :
    cost η F (a + b) = cost η (shifted F a) b := by
  rw [cost,cost,uniform_shift]
  simp only [fixed,shifted,add_vecMul,add_assoc]

theorem cost_square (η : ProbComp V) (F : Test) (z : AUX) :
    (𝔼 u, cost η F (z - binaryEmbed u) ^ 2) ≤
      𝔼 u, cost η (shifted F (z-1)) (binaryEmbed u) := by
  rw [← Fintype.expect_equiv (negBits d)
    (fun u ↦ cost η (shifted F (z-1)) (binaryEmbed (negBits d u)))
    (fun u ↦ cost η (shifted F (z-1)) (binaryEmbed u)) (fun _ ↦ rfl)]
  apply Finset.expect_le_expect
  intro u _
  rw [← cost_shift,compl,sub_add_sub_cancel]
  exact pow_le_of_le_one (cost_nn _ _ _) (cost_le _ _ _) (by decide)

def embed (F : Observer) (E : Err) (C : Seed) (Y : Samples) :=
  F (matrix C E Y.1) Y.2

noncomputable def actual (η : ProbComp V) (F : Observer) (E : Err) (C : Seed) (s : words) :=
  fixed η (embed F E C) (project s C)

noncomputable def fair (F : Observer) (E : Err) (C : Seed) := uniform (embed F E C)

noncomputable def charge {I : Type} [Fintype I] (X : I → Bits n) (d : ℕ) (δ : ℝ) :=
  (n+1:ℝ) * Real.sqrt (price X d * (NativeShort.factor n d * δ))

theorem response {I : Type} [Fintype I] (X : I → Bits n) (η : ProbComp V) (F : Observer)
    (E : Err) {δ : ℝ} (he : 0 ≤ δ)
    (h : ∀ (C : Seed) (a : AUX), (𝔼 u, cost η (shifted (embed F E C) a) (binaryEmbed u)) ≤ δ) :
    (𝔼 C : Seed, 𝔼 i, |actual η F E C (X i) - fair F E C|) ≤ charge X d δ :=
  NativeShort.bound X (fun C ↦ cost η (embed F E C)) he
    (fun C z ↦ (cost_square η (embed F E C) z).trans (h C _))

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeSpread
