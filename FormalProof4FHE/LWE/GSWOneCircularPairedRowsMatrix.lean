import FormalProof4FHE.LWE.GSWOneCircularPairedCompressionDistance

/-! # Row hybrids with the source matrix visible -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.PairedRows

open GSWSelfKey Prediction GSWSampling Security GSWStoredSecurityView
open RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open NativeBias (uniform_average iid_average coins columns row replace)
open Restriction (Masks)
open Sketch (accept)
open BoundedMoment
open Extrapolate (score)
open HelperEntropy (exchange)
open StoredParity.Circuit.Correction.Affine.Lossy.Gates (dotCost rowCost linear shifted)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open PairedCompression (embed SmallEntries)

/-! ## A binary LWE row hybrid with its source matrix visible -/

section

variable {n d q m w : ℕ} [NeZero q]
local notation "Q" => ZMod q
local notation "Rows" => Fin n → Bits d × (Fin m → ZMod q) × (Fin m → ZMod q)
local notation "Raw" => BatchTranscript (ZMod q) d m
local notation "Test" => Masks q d m → Masks q n m → ProbComp Bool
local notation "binaryGame" => LearningWithErrors.realAdvantage

theorem single (χ : ProbComp Q) (F : Raw → ProbComp Bool) :
    |(𝔼 A, expectation (coins d m χ) fun a ↦ accept (F (A,row A a))) -
      𝔼 A, expectation (coins d m χ) fun a ↦ accept (F (A,a.2.2))| =
    binaryGame (binary d m χ) F := by
  rw [advantage_eq_boolDistAdvantage,ProbComp.boolDistAdvantage]
  simp only [LearningWithErrors.realExperiment,LearningWithErrors.randomExperiment,
    LearningWithErrors.distr,LearningWithErrors.uniformDistr,binary,embeddedBatchProblem,coins,
    bind_assoc,PartialSearch.event,Span.bind_E,expectation_pure,expectation_const,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card,
    NativeBias.row,Sketch.accept]

def combine (F : Test) (i : Fin n) (x : Rows) (W : Raw) :=
  F W.1 (Matrix.of (replace i x W))

noncomputable def stage (χ : ProbComp Q) (F : Test) (l : ℕ) :=
  expectation (ProbComp.sampleIID n (coins d m χ)) fun x ↦
    𝔼 A, accept (F A (Matrix.of (columns l x A)))

theorem adjacent (χ : ProbComp Q) (F : Test) (i : Fin n) {δ : ℝ}
    (h : ∀ x, binaryGame (binary d m χ) (combine F i x) ≤ δ) :
    |stage χ F (i.val + 1) - stage χ F i.val| ≤ δ := by
  unfold stage
  rw [NativeBias.refresh _ i,NativeBias.refresh _ i
    (fun x ↦ 𝔼 A, accept (F A (Matrix.of (columns i.val x A))))]
  refine iid_average _ _ _ fun x _ ↦ ?_
  rw [exchange,exchange]
  simp only [NativeBias.replace_real,NativeBias.replace_random]
  exact (single χ (combine F i x)).le.trans (h x)

end

/-! ## Keeping the whole public matrix in a matrix LWE hybrid -/

section

variable {n d q m w : ℕ} [NeZero q]
local notation "Q" => ZMod q
local notation "Secret" => Fin n → Bits d
local notation "Rows" => Fin n → Bits d × (Fin m → ZMod q) × (Fin m → ZMod q)
local notation "Mask" => Masks q d m
local notation "Mat" => Masks q n m
local notation "Test" => Masks q d m → Masks q n m → ProbComp Bool
local notation "ordinary" => batch q d m w
local notation "binaryGame" => LearningWithErrors.realAdvantage

def factor (x : Rows) : Secret := fun i ↦ (x i).1

def errors (x : Rows) : Mat := Matrix.of fun i ↦ (x i).2.1

omit [NeZero q] in
theorem rows_end (x : Rows) (H : Mask) :
    Matrix.of (columns n x H) = embed (factor x) * H + errors x := by
  ext i j
  simp [columns,NativeBias.row,factor,errors,embed,Matrix.mul_apply,vecMul,dotProduct]

noncomputable def plain (F : Test) := 𝔼 H, 𝔼 M, accept (F H M)

noncomputable def binaryRows (χ : ProbComp Q) (F : Test) :=
  expectation (ProbComp.sampleIID n (coins d m χ)) fun x ↦
    𝔼 H, accept (F H (embed (factor x) * H + errors x))

theorem start (χ : ProbComp Q) (F : Test) : stage χ F 0 = plain F := by
  have h (x : Rows) (A : Mask) : columns 0 x A = (fun j ↦ (x j).2.2) := by
    funext j; simp [columns]
  simp only [stage,plain,h]
  rw [exchange]
  refine Finset.expect_congr rfl fun A _ ↦ ?_
  refine (NativeBias.filler (d := d) χ (fun y ↦ accept (F A (Matrix.of y)))).trans ?_
  exact Fintype.expect_equiv Matrix.of _ _ fun _ ↦ rfl

theorem finish (χ : ProbComp Q) (F : Test) : stage χ F n = binaryRows χ F := by
  simp only [stage,binaryRows,rows_end]

/-- One ordinary binary LWE challenge per hybrid step suffices with
all rows and the entire source matrix available to the test. -/
theorem matrix_bound (χ : ProbComp Q) (F : Test) {δ : ℝ}
    (h : ∀ i x, binaryGame (binary d m χ) (combine F i x) ≤ δ) :
    |binaryRows χ F - plain F| ≤ n * δ := by
  have hx (j : ℕ) (hj : j ≤ n) : |stage χ F j - stage χ F 0| ≤ j * δ := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.cast_succ,add_mul,one_mul,add_comm _ δ]
      refine (abs_sub_le _ (stage χ F j) _).trans ?_
      exact add_le_add (adjacent χ F ⟨j,hj⟩ (h _)) (ih (by omega))
  rw [← finish,← start χ]
  exact hx n le_rfl

end

/-! ## Uniform secret rows by averaging public translations of binary rows -/

section

variable {n d q m w : ℕ} [NeZero q]
local notation "Q" => ZMod q
local notation "S" => Fin d → ZMod q
local notation "Key" => Fin n → Fin d → ZMod q
local notation "Test" => Masks q d m → Masks q n m → ProbComp Bool
local notation "binaryGame" => LearningWithErrors.realAdvantage

def shift (T : Key) (F : Test) : Test := fun H M ↦ F H (Matrix.of T * H + M)

noncomputable def uniformRows (χ : ProbComp Q) (F : Test) :=
  expectation (ProbComp.sampleIID n (coins d m χ)) fun x ↦
    𝔼 H, 𝔼 X : (Key), accept (F H (Matrix.of X * H + errors x))

theorem shift_uniform (T : Key) (F : Test) : plain (shift T F) = plain F := by
  refine Finset.expect_congr rfl fun H _ ↦ ?_
  exact Fintype.expect_equiv (Equiv.addLeft (Matrix.of T * H)) _ _ fun _ ↦ rfl

theorem shift_binary (χ : ProbComp Q) (F : Test) :
    (𝔼 T, binaryRows χ (shift T F)) = uniformRows χ F := by
  simp only [binaryRows,uniformRows,← exchange]
  refine congrArg (expectation _) (funext fun x ↦ ?_)
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun H _ ↦ ?_
  let u := fun i ↦ (binaryEmbed (factor x i) : S)
  refine Fintype.expect_equiv (Equiv.addRight u) _ _ fun T ↦ ?_
  have ha : Matrix.of (T + u) = Matrix.of T + (embed (factor x) : Masks q n d) := rfl
  simp only [shift,Equiv.coe_addRight,ha,Matrix.add_mul,add_assoc]

theorem shifted_bound (χ : ProbComp Q) (F : Test) {δ : ℝ}
    (h : ∀ T i x, binaryGame (binary d m χ) (combine (shift T F) i x) ≤ δ) :
    |uniformRows χ F - plain F| ≤ n * δ := by
  rw [← shift_binary]
  have he : plain F = 𝔼 T, plain (shift T F) := by
    simp only [shift_uniform,Finset.expect_const Finset.univ_nonempty]
  rw [he]
  exact uniform_average _ _ fun T ↦ matrix_bound χ _ (h T)

end

end FormalProof4FHE.LWE.GSWOneCircular.PairedRows
