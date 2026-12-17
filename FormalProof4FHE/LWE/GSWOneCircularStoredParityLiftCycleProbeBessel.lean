import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftCycleProbeDiagonal

/-! # Bounding a key-dependent list of parity coefficients -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open scoped Classical

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "K" => real (native k) N (publicSamples k) (fresh k)
local notation "U" => ideal (native k) N (publicSamples k)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)

open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
local notation "AType" => Mask k
local notation "Z" => zero (native k) N (publicSamples k) (fresh k)
local notation "noise" => ProbComp.sampleIID M (fresh k)

open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)
local notation "Q" => StoredParity.signal (native k) (publicSamples k)
local notation "R" => ZMod (modulus k)
local notation "W" => (2 : ZMod (modulus k)) ^ cutoff k


local notation "E" => allBits k
local notation "sig" => Triangle.signal (q := modulus k) 0
local notation "V" => Vertices k
local notation "Piv" => Edges k

local notation "I" => Fin (dimension k)
local notation "entry" => Orbit.scalar (allBits k)

local notation "J" => Triangle.Index (dimension k)


attribute [local instance] dim_ne
local notation "T" => direction k
local notation "nSq" => (dimension k * dimension k : ℕ)

open IntervalCover.Circuit IntervalCover.Circuit.Gates.Validation
open IntervalCover.Circuit.Gates.Decode
variable (D : ViewObserver k)

local notation "μ" => path (direction k) (duration.eval k)
variable (i : Fin (dimension k)) (idx : ∀ j, Fin (dimension j)) (O : ∀ j, ViewObserver j)
    (hl : Hard dimension) (B : Polynomial ℕ) (ho : Small O B)

variable (m : ℕ)
local notation "Arr" => Fin m → Edges k
local notation "ν" => ProbComp.sampleIID m μ

variable (r : ℕ)
local notation "X" => Sample k
local notation "Y" => Edges k
local notation "𝒯" => target k
local notation "LeftFn" => Sample k → Edges k → Fin r → ℝ
local notation "RightFn" => Edges k → Fin r → ℝ

open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable (f : Guess k) (S : Finset (Fin (dimension k)))


open Affine.Digits
local notation "src" => Correction.source k
local notation "blind" => ($ᵗ Secret k)
variable (plan : Feedback.Plan k)

variable (freq : Fin m → Finset (Fin (dimension k))) (h : Secret k → ℝ)

theorem bessel_list (hi : Function.Injective freq) :
    ∑ i, (coefficient k (freq i) h)^2 ≤ expectation blind (fun t ↦ (h t)^2) := by
  let L := applyProbe k m (kernelTerm k m freq)
  have he : (expectation blind fun s ↦ (L h s)^2) =
      expectation blind fun s ↦ L h s * h s := by
    simp only [sq]
    unfold L
    rw [← symmetric_avg,repeated_avg k m freq hi]
  have hu := wave_contractive k m freq hi h
  change (expectation blind fun s ↦ (L h s)^2) ≤ _ at hu
  rw [he] at hu
  unfold L at hu
  simp_rw [fourier_sum,Finset.sum_mul,sum_expect] at hu
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_)) hu
  rw [sq]
  conv_rhs => enter [2,s]; rw [mul_comm (wave k _ s),mul_assoc]
  rw [expectation_const_mul]
  rfl

theorem adaptive_value (hi : Function.Injective freq) (s : Secret k) :
    (applyProbe k m (kernelTerm k m freq) h s)^2 ≤
      m * expectation blind (fun t ↦ (h t)^2) := by
  rw [fourier_sum]
  have hw (i : Fin m) : (wave k (freq i) s)^2 = 1 := by
    rw [← sq_abs,wave_abs,one_pow]
  have ht := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i ↦ wave k (freq i) s) (fun i ↦ coefficient k (freq i) h)
  simp only [hw,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at ht
  exact ht.trans (mul_le_mul_of_nonneg_left (bessel_list k m freq h hi) (by positivity))

noncomputable def projectList (A : Menu k) (s : Secret k) :=
  ∑ a ∈ A, wave k a s * coefficient k a h

theorem project_index (A : Menu k) :
    ∃ p : Fin A.card → Finset (Fin (dimension k)), Function.Injective p ∧
      (∀ a ∈ A, ∃ i, p i = a) ∧
      ∀ g, projectList k g A = applyProbe k A.card (kernelTerm k A.card p) g := by
  let e : Fin A.card ≃ ↥A := Fintype.equivOfCardEq (by simp)
  refine ⟨fun i ↦ (e i).val,fun _ _ he ↦ e.injective (Subtype.ext he),
    fun a ha ↦ ⟨e.symm ⟨a,ha⟩,by simp⟩,fun g ↦ ?_⟩
  funext s
  rw [projectList,fourier_sum,← Finset.sum_attach]
  exact (Fintype.sum_equiv e _ _ (fun _ ↦ rfl)).symm

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
