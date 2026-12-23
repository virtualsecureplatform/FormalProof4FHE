import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstProbeSpanCompress

/-! # Polynomial circuits for XORs of sampled responses -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.ProbeSpan
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate
open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "W" => width k
local notation "S" => StoredParity.Circuit.wires k
local notation "V" => View k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "raw" => batch (modulus k) N M W

open Restriction
open Tangent.Clique.Direct.MaskCell.Block
variable {r : ℕ}
local notation "D" => r
local notation "H" => Prediction.Bits (D)
local notation "L" => Prediction.Bits (N-D)
local notation "Z" => batch (modulus k) D M W
local notation "T" => BatchTranscript R D M
local notation "J" => Masks (modulus k) (N-D) M
variable (e : Fin r ⊕ Fin (dimension k - r) ≃ Fin (dimension k))
variable (O : Prediction.Bits (dimension k - r) → View k → Bool)

variable (p : Plan k) (f : Guess k)
local notation "Obs" => PublicTest r k
variable {t m : ℕ} (X : Fin t → Prediction.Bits r) (C : Fin m → Prediction.Bits t)

noncomputable def probeTest : Obs := fun b v ↦
  member (packed (response k e p f v b) X C) (known k e b)

theorem response_build (P : Polynomial ℕ) (hf : ∀ i, Builds S {fun v ↦ f v i} (P.eval k))
    (b : L) (z : H) (j : Fin N) :
    Builds S {fun v ↦ response k e p f v b z j} ((Gates.budget P 1).eval k) := by
  obtain ⟨j₀,rfl⟩ := e.surjective j
  cases j₀ with
  | inl a =>
    simp only [response,known,join,Equiv.coe_fn_mk,e.symm_apply_apply,Sum.elim_inl]
    exact (Builds.constant _ _).budget (Nat.zero_le _)
  | inr a =>
    have hg := Gates.output k p f hf (join e Bool (z,b)) 1 (e (.inr a))
    simp only [response,known,disclose,join,Equiv.coe_fn_mk,Equiv.coe_fn_symm_mk,
      e.symm_apply_apply,Sum.elim_inr,Gates.eval,Polynomial.eval_one]
    exact hg

noncomputable def xorCost (P T₀ : Polynomial ℕ) :=
  testPoly (T₀*(0+Gates.budget P 1+1+1))

theorem probe_build (P T₀ : Polynomial ℕ) (hf : ∀ i, Builds S {fun v ↦ f v i} (P.eval k))
    (ht : t ≤ T₀.eval k) (hm : m ≤ N) (b : L) :
    Builds S {probeTest k e p f X C b} ((xorCost P T₀).eval k) := by
  apply member_build k (fun v ↦ packed (response k e p f v b) X C)
    (known k e b) (T₀*(0+Gates.budget P 1+1+1)) (by rwa [Fintype.card_fin])
  intro i j
  have h := dot_build (fun _ : V ↦ C i) (fun v l ↦ response k e p f v b (X l) j)
    (fun _ ↦ Builds.constant S _) (fun l ↦ response_build k e p f P hf b (X l) j) Finset.univ
  rw [Finset.card_univ,Fintype.card_fin] at h
  simp only [Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_zero,Polynomial.eval_one]
  exact h.budget (Nat.mul_le_mul_right _ ht)

noncomputable def packedRate :=
  expectation (source k) fun x ↦ detected (row k e p f x) (known k e (disclose k e x.1)) X C

open Correction.Affine.Digits.Feedback (delta)

theorem packed_eq : packedRate k e p f X C = observed k e (probeTest k e p f X C) := by
  simp only [packedRate,observed,source,Pair.instanceDraw,Span.bind_E,expectation_pure]
  apply congrArg (expectation _)
  funext s
  rw [SquaredBias.expectation_uniform_eq_sum_div,SquaredBias.expectation_uniform_eq_sum_div]
  refine congrArg (fun z : ℝ ↦ z / _) ?_
  symm
  refine Fintype.sum_equiv (Equiv.addRight (delta k p s)) _ _ fun A ↦ ?_
  apply congrArg (expectation _)
  funext b
  have he : row k e p f (s,(A + delta k p s,binaryEmbed s ᵥ* (A + delta k p s) + b)) =
      response k e p f (save (A,binaryEmbed s ᵥ* A + b)) (disclose k e s) := by
    funext z
    simp only [row,response,Basin.translated]
  simp only [probeTest,detected,Equiv.coe_addRight,he]
  rfl


end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.ProbeSpan
