import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstProbeSpanLaw

/-! # Testing the exposed coordinates against shifted decoder responses -/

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

open Restriction Extrapolate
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
variable (d : ℕ)
local notation "I" => Subtype (fun i ↦ i ∈ probes r d)

def known (b : L) := join e Bool (origin D,b)

def response (v : V) (b : L) (x : H) : Secret k :=
  known k e (disclose k e (step k p f v (join e Bool (x,b))))

noncomputable def detector : Obs := fun b v ↦
  member (fun i : I ↦ response k e p f v b i.val) (known k e b)

noncomputable def probeCost (P : Polynomial ℕ) := testPoly (Gates.budget P 1)

theorem detector_gates (P : Polynomial ℕ) (hf : ∀ i, Builds S {fun v ↦ f v i} (P.eval k))
    (hI : Fintype.card I ≤ N) (b : L) :
    Builds S {detector k e p f d b} ((probeCost P).eval k) := by
  apply member_build k (fun v (i : I) ↦ response k e p f v b i.val)
    (known k e b) (Gates.budget P 1) hI
  intro i j
  obtain ⟨z,rfl⟩ := e.surjective j
  cases z with
  | inl a =>
    simp only [response,known,join,Equiv.coe_fn_mk,e.symm_apply_apply,Sum.elim_inl]
    exact (Builds.constant _ _).budget (Nat.zero_le _)
  | inr a =>
    have hg := Gates.output k p f hf (join e Bool (i.val,b)) 1 (e (.inr a))
    simp only [response,known,disclose,join,Equiv.coe_fn_mk,Equiv.coe_fn_symm_mk,
      e.symm_apply_apply,Sum.elim_inr,Gates.eval,Polynomial.eval_one]
    exact hg

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.ProbeSpan
