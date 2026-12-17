import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftCycleProbeMoving

/-! # Adaptive parity lists on the unchanged fresh GSW key -/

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

abbrev Schedule (j : ℕ) := ℕ → Menu j

def Scheduled (menus : ∀ j, Schedule j) :=
  ∀ d, Sparse (fun j ↦ menus j d)

variable (A : Schedule k)

def visibleScore (x : X) :=
  ∀ d, Retained k d (A d) x.1 (fun t ↦ (overlap k (Feedback.Basin.update k plan f x t) t)^d)

theorem visible_supported (x : X) (hs : f (original k x) = x.1)
    (hc : ∀ d, ∃ C : Menu k, C.card ≤ roomModes k d ∧
      SupportedBy k (A d ∪ C) (fun t ↦ (overlap k (Feedback.Basin.update k plan f x t) t)^d)) :
    visibleScore k f plan A x := by
  intro d
  obtain ⟨C,hn,hh⟩ := hc d
  refine retain_supported k d _ _ _ ?_ C hn hh
  have he : Feedback.Basin.update k plan f x x.1 = x.1 := by
    rw [Feedback.Basin.correct]
    exact hs
  simp [he,overlap,matchSign]

theorem visible_adaptive (x : X) (hs : f (original k x) = x.1)
    (C : Menu k) (hc : C.card ≤ (k+1)^4) (hh : scoreModel k f plan C x) :
    visibleScore k f plan A x := by
  apply visible_supported k f plan A x hs
  intro d
  exact ⟨iterMenu k C d,(iter_size k C d).trans (Nat.pow_le_pow_left hc d),
    support_mono k _ _ Finset.subset_union_right (support_pow k C hh d)⟩

theorem visible_fixed (x : X) (hs : f (original k x) = x.1)
    (C : Menu k) (hh : scoreModel k f plan C x) :
    visibleScore k f plan (iterMenu k C) x := by
  apply visible_supported k f plan _ x hs
  intro d
  exact ⟨∅,by simp,support_mono k _ _ Finset.subset_union_left (support_pow k C hh d)⟩

theorem visible_translate :
    portion k (visibleScore k f plan A) =
      portion k (fun x ↦ ∀ d, adaptiveEvent k f plan d (A d) x) := by
  simp only [portion,source,Pair.instanceDraw,Span.bind_E,expectation_pure]
  apply congrArg (expectation _)
  funext s
  rw [SquaredBias.expectation_uniform_eq_sum_div,SquaredBias.expectation_uniform_eq_sum_div]
  refine congrArg (fun z : ℝ ↦ z / _) ?_
  symm
  refine Fintype.sum_equiv (Equiv.addRight (Feedback.delta k plan s)) _ _ fun a ↦ ?_
  apply congrArg (expectation _)
  funext e
  simp only [visibleScore,Equiv.coe_addRight,Feedback.Basin.translated,adaptiveEvent]
  rfl

variable (F : ∀ j, Guess j) (hf : ∀ j i, Builds (wires j) {fun v ↦ F j v i} (B.eval j))
    (plans : ∀ j, Feedback.Plan j) (menus : ∀ j, Schedule j)

include hl hf in
theorem visible_secure (h : Scheduled menus) :
    negligible (fun j ↦ ENNReal.ofReal (portion j (visibleScore j (F j) (plans j) (menus j)))) := by
  simp_rw [visible_translate]
  apply moving_secure hl B F hf plans
  intro d
  exact ⟨_,h d,fun _ _ hx ↦ hx d⟩

variable (law : ProbComp (Feedback.Plan k)) (laws : ∀ j, ProbComp (Feedback.Plan j))

noncomputable def visibleMass (x : X) :=
  expectation law fun q ↦ if visibleScore k f q A x then (1:ℝ) else 0

include hl hf in
theorem visible_average (h : Scheduled menus) :
    negligible (fun j ↦ ENNReal.ofReal (expectation (source j)
      (visibleMass j (F j) (menus j) (laws j)))) := by
  choose q _ hq using fun j ↦ Finset.exists_max_image Finset.univ
    (fun q ↦ portion j (visibleScore j (F j) q (menus j))) Finset.univ_nonempty
  refine negligible_of_le ?_ (visible_secure hl B F hf q menus h)
  intro j
  apply ENNReal.ofReal_le_ofReal
  unfold visibleMass
  rw [Public.swap]
  conv_rhs => rw [← expectation_const (laws j) (portion _ _)]
  exact Span.mono_E _ fun p ↦ hq j p (Finset.mem_univ _)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
