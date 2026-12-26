import FormalProof4FHE.LWE.GSWOneCircularAdaptiveRowsSecurity

/-! # Reindexing an input while preserving its LWE residual -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.RowTransport
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open Extrapolate (score)
open Mini.Remix (atRoot smaller)
open NativeBias (uniform_average iid_average)
open LeftoverHash (binarySubsetSum)
open TFHE.NoiseBounds
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)

open NativeParity (accept offset)
open NativePublic (run)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary

open SecretCube (act Ready)
open ResponseLabel (gap)
open NativeShift (shifted)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe_blank)

/-! ## Reindexing a full batch without changing its residual -/

section

variable {n m q : ℕ}
local notation "Q" => ZMod q
local notation "K" => Bits n
local notation "Mask" => Matrix (Fin n) (Fin m) (ZMod q)
local notation "Body" => Fin m → ZMod q
local notation "Raw" => BatchTranscript (ZMod q) n m
local notation "Test" => BatchTranscript (ZMod q) n m → ProbComp Bool

def Preserves (s : K) (f : Raw → Raw) :=
  Function.Injective f ∧ ∀ X, offset s (f X) = offset s X

def entry (s : K) (z : Body) (A : Mask) : Raw :=
  (A,binaryEmbed s ᵥ* A + z)

theorem restore (s : K) (f : Raw → Raw) (h : Preserves s f)
    (z : Body) (A : Mask) : entry s z (f (entry s z A)).1 = f (entry s z A) := by
  refine Prod.ext rfl ?_
  have he := h.2 (entry s z A)
  unfold NativeParity.offset at he
  rw [show (entry s z A).2 - binaryEmbed s ᵥ* (entry s z A).1 = z from
    add_sub_cancel_left _ _] at he
  exact (eq_sub_iff_add_eq'.mp he.symm)

variable [NeZero q]

theorem within (s : K) (f : Raw → Raw) (h : Preserves s f)
    (z : Body) (J : Raw → ℝ) :
    (𝔼 A, J (f (entry s z A))) = 𝔼 A, J (entry s z A) := by
  let u := fun A ↦ (f (entry s z A)).1
  have hu : Function.Injective u := by
    intro A B he
    have hh := congrArg (entry s z) he
    unfold u at hh
    rw [restore s f h,restore s f h] at hh
    exact congrArg Prod.fst (h.1 hh)
  let e := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hu)
  refine Fintype.expect_equiv e _ _ fun A ↦ ?_
  exact congrArg J (restore s f h _ _).symm

theorem unchanged (χ : ProbComp Q) (s : K) (f : Raw → Raw) (h : Preserves s f)
    (Z : Raw) (F : Test) : run χ s Z (F ∘ f) = run χ s Z F := by
  rw [NativeParity.offset_run,NativeParity.offset_run χ s Z F]
  simp only [run,score,Tangent.Twin.fixed,bind_assoc,LawfulMonad.pure_bind,PartialSearch.event,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card,
    Prod.mk_add_mk,add_zero,add_assoc]
  rw [← HelperEntropy.exchange,← HelperEntropy.exchange]
  refine congrArg (expectation _) (funext fun e ↦ ?_)
  exact within s f h (e + offset s Z) (accept F)

end

/-! ## Bounding the uncovered part using the zero branch -/

section

variable {n m q : ℕ}
local notation "Q" => ZMod q
local notation "K" => Bits n
local notation "Raw" => BatchTranscript (ZMod q) n m
local notation "Test" => BatchTranscript (ZMod q) n m → ProbComp Bool

variable [NeZero q]
open Tangent.Clique.Direct.Reorder.Block

theorem compare_run (χ : ProbComp Q) (s : K) (Z : Raw) (F G : Test)
    (h : ∀ X, accept F X ≤ accept G X) :
    run χ s Z F ≤ run χ s Z G := by
  simp only [run,Fixed.expand]
  exact Finset.sum_le_sum fun X _ ↦ mul_le_mul_of_nonneg_left (h (X+Z)) ENNReal.toReal_nonneg

theorem compare_sum (χ : ProbComp Q) (s : K) (Z : Raw) (D E F : Test)
    (h : ∀ X, accept D X ≤ accept E X + accept F X) :
    run χ s Z D ≤ run χ s Z E + run χ s Z F := by
  simp only [run,Fixed.expand,← Finset.sum_add_distrib,← mul_add]
  exact Finset.sum_le_sum fun X _ ↦ mul_le_mul_of_nonneg_left (h (X+Z)) ENNReal.toReal_nonneg

omit [NeZero q] in
theorem sandwich {d e f d' e' f' b : ℝ} (he : e ≤ d) (hd : d ≤ e+f) (he' : e' ≤ d')
    (hd' : d' ≤ e'+f') (hb : f' ≤ b) :
    |d-d'| ≤ |e-e'| + |f-f'| + b := by
  apply abs_sub_le_iff.mpr
  constructor
  · linarith only [hd,he',hb,le_abs_self (e-e'),le_abs_self (f-f')]
  linarith only [hd',he,hb,neg_le_abs (e-e'),abs_nonneg (f-f')]

/-- A pointwise lower estimate and an upper bound for the missing
acceptance mass need comparisons. Only the latter's zero-branch mean
is charged as uncovered probability. -/
theorem bound (χ : ProbComp Q) (s : K) (Z : Raw) (D E F G : Test)
    (f : Raw → Raw) (hf : Preserves s f)
    (he : ∀ X, accept E X ≤ accept D (f X))
    (hd : ∀ X, accept D (f X) ≤ accept E X + accept F X)
    (hg : ∀ X, accept F X ≤ accept G (f X)) :
    |run χ s Z D - run χ s 0 D| ≤
      |run χ s Z E - run χ s 0 E| + |run χ s Z F - run χ s 0 F| + run χ s 0 G := by
  rw [← unchanged χ s f hf Z D,← unchanged χ s f hf 0 D,← unchanged χ s f hf 0 G]
  exact sandwich (compare_run χ s Z _ _ he) (compare_sum χ s Z _ _ _ hd)
    (compare_run χ s 0 _ _ he) (compare_sum χ s 0 _ _ _ hd) (compare_run χ s 0 _ _ hg)

end

end FormalProof4FHE.LWE.GSWOneCircular.RowTransport
