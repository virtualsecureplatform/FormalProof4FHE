import FormalProof4FHE.LWE.GSWOneCircularStoredParityFeedbackBasin
import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftCycleProbePieces

/-! # Transferring the score bound to the unchanged fresh GSW key -/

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

variable (A : Menu k)

def scoreModel (x : X) :=
  SupportedBy k A (fun t ↦ overlap k (Feedback.Basin.update k plan f x t) t)

noncomputable def fittedHit (x : X) : ℝ :=
  if scoreModel k f plan A x then reward k f x (actual k x) else 0

theorem fitted_eq (x : X) :
    fittedHit k f plan A x =
      if Feedback.Basin.update k plan f x x.1 = x.1 ∧ scoreModel k f plan A x
      then (1:ℝ) else 0 := by
  rw [Feedback.Basin.correct]
  unfold fittedHit reward
  split_ifs <;> grind

theorem fitted_pos (x : X) : 0 ≤ fittedHit k f plan A x := by
  rw [fitted_eq]
  split <;> norm_num

theorem fitted_translate :
    expectation src (fittedHit k f plan A) = portion k (hitModel k f plan A) := by
  simp only [portion,source,Pair.instanceDraw,Span.bind_E,expectation_pure]
  apply congrArg (expectation _)
  funext s
  rw [SquaredBias.expectation_uniform_eq_sum_div,SquaredBias.expectation_uniform_eq_sum_div]
  refine congrArg (fun z : ℝ ↦ z / _) ?_
  symm
  refine Fintype.sum_equiv (Equiv.addRight (Feedback.delta k plan s)) _ _ fun a ↦ ?_
  apply congrArg (expectation _)
  funext e
  simp only [fitted_eq,scoreModel,Equiv.coe_addRight,Feedback.Basin.translated,
    hitModel,answer]
  unfold scoreAt answer
  congr 1

variable (F : ∀ j, Guess j) (hf : ∀ j i, Builds (wires j) {fun v ↦ F j v i} (B.eval j))
    (plans : ∀ j, Feedback.Plan j) (menus : ∀ j, Menu j)

include hl hf in
theorem fitted_secure (h : Admissible menus) :
    negligible (fun j ↦ ENNReal.ofReal
      (expectation (source j) (fittedHit j (F j) (plans j) (menus j)))) := by
  simp_rw [fitted_translate]
  exact menu_secure hl B F hf plans menus h

variable (d : ℕ)

noncomputable def localHit (x : X) :=
  if LocalOutputs k d (Feedback.Basin.update k plan f x)
    then reward k f x (actual k x) else 0

include hl hf in
theorem local_hit_secure :
    negligible (fun j ↦ ENNReal.ofReal (expectation (source j) (localHit j (F j) (plans j) d))) := by
  refine negligible_of_le ?_ (fitted_secure hl B F hf plans _ (short_admissible d))
  intro j
  apply ENNReal.ofReal_le_ofReal
  apply Span.mono_E
  intro x
  unfold localHit
  split
  next h =>
    have he : scoreModel j (F j) (plans j) (shortMenu j d) x := local_score j d _ h
    rw [fittedHit,ite_eq_left he]
  exact fitted_pos _ _ _ _ _

variable (law : ProbComp (Feedback.Plan k))

noncomputable def planMass (x : X) :=
  expectation law fun q ↦ if scoreModel k f q A x then (1:ℝ) else 0

theorem plan_mass_eq (x : X) :
    reward k f x (actual k x) * planMass k f A law x =
      expectation law fun q ↦ fittedHit k f q A x := by
  rw [planMass,← expectation_const_mul]
  apply congrArg (expectation _)
  funext q
  unfold fittedHit
  split <;> simp

variable (laws : ∀ j, ProbComp (Feedback.Plan j))

include hl hf in
theorem average_secure_model (h : Admissible menus) :
    negligible (fun j ↦ ENNReal.ofReal (expectation (source j) fun x ↦
      reward j (F j) x (actual j x) * planMass j (F j) (menus j) (laws j) x)) := by
  choose q _ hq using fun j ↦ Finset.exists_max_image Finset.univ
    (fun q ↦ expectation (source j) (fittedHit j (F j) q (menus j))) Finset.univ_nonempty
  refine negligible_of_le ?_ (fitted_secure hl B F hf q menus h)
  intro j
  apply ENNReal.ofReal_le_ofReal
  simp_rw [plan_mass_eq]
  rw [Public.swap]
  conv_rhs => rw [← expectation_const (laws j) (expectation _ _)]
  exact Span.mono_E _ fun p ↦ hq j p (Finset.mem_univ _)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
