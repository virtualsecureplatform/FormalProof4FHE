import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftCycleProbeGenuine

/-! # Public kernel checks and score complexity on the same successful draw -/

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

def original (x : X) := save (x.2 + actual k x)

theorem original_law (h : View k → ℝ) :
    expectation K h = expectation src (fun x ↦ h (original k x)) := by
  rw [expectation_congr_evalDist (Public.operational k),expectation_map,target,expectation_map]
  rfl

theorem original_good (x : X) (hx : x ∈ support src) (hf : f (original k x) = x.1) :
    Good k f (original k x) 0 := by
  let y := (x.1,x.2 + actual k x)
  have hy : y ∈ support 𝒯 := by
    rw [target,support_map,Set.mem_image]
    exact ⟨x,hx,rfl⟩
  apply (good_display k f y).mpr
  change Rows.accepts k y.2 (f (original k x))
  rw [hf]
  exact Rows.actual_accepts k y hy

variable (g : Guess k) (b l u : ℕ) (A : Menu k) (law : ProbComp (Feedback.Plan k))

def Survives (x : X) :=
  f (original k x) = x.1 ∧ Good k f (original k x) 0 ∧
    ¬Witness k f (original k x) b ∧
    (l:ℝ) * exceptionRate k m f g (original k x) < 1 ∧
    (u:ℝ) * planMass k f A law x < 1

noncomputable def paid := expectation src fun x ↦
  reward k f x (actual k x) * planMass k f A law x

theorem plan_pos (x : X) : 0 ≤ planMass k f A law x := by
  unfold planMass expectation
  refine Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ?_
  dsimp only
  split <;> norm_num

theorem joint_bounds :
    portion k (Survives k m f g b l u A law) ≤ wins k f ∧
    wins k f ≤ portion k (Survives k m f g b l u A law) +
      (covered k f b + ((l:ℝ) * expectation K (exceptionRate k m f g) +
        (u:ℝ) * paid k f A law)) := by
  let F : ∀ j, Guess j := Function.update (fun _ _ _ ↦ false) k f
  have h := Correction.diagonal F k
  simp only [F,Function.update_self] at h
  rw [h,portion,covered,original_law,original_law,paid,← expectation_const_mul,
    ← expectation_const_mul,← expectation_add,← expectation_add,← expectation_add]
  constructor
  · apply Span.mono_E
    intro x
    change (if Survives k m f g b l u A law x then (1:ℝ) else 0) ≤
      if f (original k x) = x.1 then 1 else 0
    split
    next hs => rw [ite_eq_left hs.1]
    split <;> norm_num
  unfold expectation
  refine Finset.sum_le_sum fun x _ ↦ ?_
  by_cases hx : x ∈ support src
  · apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
    dsimp only
    have hn := mul_nonneg (Nat.cast_nonneg (α := ℝ) l)
      (rate_pos k m f g (original k x))
    have hp := mul_nonneg (Nat.cast_nonneg (α := ℝ) u) (plan_pos k f A law x)
    rw [show reward k f x (actual k x) = (if f (original k x) = x.1 then (1:ℝ) else 0)
      from rfl]
    by_cases hs : f (original k x) = x.1
    · have hg := original_good k f x hx hs
      simp only [Survives,hs,hg,true_and,ite_true,one_mul]
      split_ifs <;> grind
    simp only [Survives,hs,false_and,ite_false,zero_mul,mul_zero]
    split <;> linarith
  simp [probOutput_eq_zero_of_not_mem_support hx]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
