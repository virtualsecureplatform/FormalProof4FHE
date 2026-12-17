import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftCycleProbeBessel

/-! # A common projection and an adaptive list on the same input -/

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

variable (d : ℕ) (A : Menu k)

def roomModes (j r' : ℕ) := ((j+1)^4)^r'

def Retained (s : Secret k) (h : Secret k → ℝ) : Prop :=
  ∃ C : Menu k, C.card ≤ roomModes k d ∧
    ((N:ℝ)^d)^2 ≤ 4 * (projectList k h (A ∪ C) s)^2

theorem retain_supported (s : Secret k) (h : Secret k → ℝ) (he : h s = (N:ℝ)^d)
    (C : Menu k) (hc : C.card ≤ roomModes k d) (hh : SupportedBy k (A ∪ C) h) :
    Retained k d A s h := by
  obtain ⟨p,hi,hu,hp⟩ := project_index k (A ∪ C)
  refine ⟨C,hc,?_⟩
  rw [hp,support_fix k _ _ p hi hu hh,he]
  nlinarith [sq_nonneg ((N:ℝ)^d)]

theorem retained_bound (s : Secret k) (h : Secret k → ℝ) (ht : Retained k d A s h) :
    ((N:ℝ)^d)^2 ≤ 8 * ((projectList k h A s)^2 +
      roomModes k d * expectation blind (fun t ↦ (h t)^2)) := by
  obtain ⟨C,hc,hh⟩ := ht
  have he : projectList k h (A ∪ C) s =
      projectList k h A s + projectList k h (C \ A) s := by
    unfold projectList
    rw [← Finset.sum_union Finset.disjoint_sdiff,Finset.union_sdiff_self_eq_union]
  rw [he] at hh
  obtain ⟨p,hi,_,hp⟩ := project_index k (C \ A)
  rw [hp] at hh
  have hb := adaptive_value k _ p h hi s
  have hn : 0 ≤ expectation blind (fun t ↦ (h t)^2) := by
    rw [← expectation_const blind (0:ℝ)]
    exact Span.mono_E _ fun _ ↦ sq_nonneg _
  have hs := hb.trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr ((Finset.card_le_card Finset.sdiff_subset).trans hc)) hn)
  nlinarith [sq_nonneg (projectList k h A s -
    applyProbe k _ (kernelTerm k _ p) h s)]

def adaptiveEvent (x : X) :=
  Retained k d A x.1 (probePower k f plan d x.2)

theorem adaptive_energy (ε δ : ℝ)
    (hp : (expectation src fun x ↦
      (projectList k (probePower k f plan d x.2) A x.1)^2) ≤ ε)
    (hr : (expectation src fun x ↦ rawMoment k f plan d x.2) ≤ δ) :
    ((N:ℝ)^d)^2 * portion k (adaptiveEvent k f plan d A) ≤
      8 * (ε + roomModes k d * δ) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (add_le_add hp (mul_le_mul_of_nonneg_left hr (by positivity))) (by norm_num))
  rw [portion,← expectation_const_mul,← expectation_const_mul,← expectation_add,
    ← expectation_const_mul]
  apply Span.mono_E
  intro x
  split
  next h => rw [mul_one]; exact retained_bound k d A _ _ h
  rw [mul_zero]
  have hn : 0 ≤ rawMoment k f plan d x.2 := by
    rw [← expectation_const blind (0:ℝ)]
    exact Span.mono_E _ fun _ ↦ sq_nonneg _
  positivity

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
