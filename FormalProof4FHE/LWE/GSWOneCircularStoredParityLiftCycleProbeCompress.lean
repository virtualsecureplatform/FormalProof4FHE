import FormalProof4FHE.LWE.GSWOneCircularStoredParityFeedbackDegreeIsolation
import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftCycleProbeOrbit

/-! # Approximate image bounds by Boolean isolation -/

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



def CloseImage (s : Secret k) (g : Secret k → Secret k) (b : ℕ) : Prop :=
  ∃ (A : Secret k → Secret k) (d r' : ℕ),
    (∀ j, Feedback.Degree.Low d (fun a ↦ A a j)) ∧ 2^(d*r') ≤ b ∧
    ∃ S' : Finset (Secret k), S'.card < 2^r' ∧ A s ∉ S' ∧
      2 * (b:ℝ) * Feedback.Degree.mass (fun a ↦ decide (A a ∉ S' ∧ ¬Exceptional k (g a) s)) ≤ 1

theorem close_image_lower (s : Secret k) (g : Secret k → Secret k) (b : ℕ)
    (hc : CloseImage k s g b) : 1 ≤ 2 * (b:ℝ) * aligned k s g := by
  obtain ⟨A,d,r',ha,hb,C,hs,hy,hc⟩ := hc
  obtain ⟨h,hl,he,hz⟩ := Feedback.Degree.Isolation.separate ha (A s) r' C hy hs
  let err := fun a ↦ decide (A a ∉ C ∧ ¬Exceptional k (g a) s)
  have ht := Feedback.Degree.support (d*r') (fun a ↦ h (A a)) hl s he
  have hu : Feedback.Degree.mass (fun a ↦ h (A a)) ≤ aligned k s g + Feedback.Degree.mass err := by
    unfold Feedback.Degree.mass aligned
    rw [← Finset.expect_add_distrib]
    refine Finset.expect_le_expect fun a _ ↦ ?_
    by_cases hm : A a ∈ C
    · simp [hz _ hm,Feedback.Degree.bit,err,hm]
      split <;> norm_num
    by_cases hx : Exceptional k (g a) s <;> cases hh : h (A a) <;>
      norm_num [Feedback.Degree.bit,err,hm,hx,hh]
  have hh : 1 ≤ (b:ℝ) * (aligned k s g + Feedback.Degree.mass err) := by
    refine ht.trans (mul_le_mul (by exact_mod_cast hb) hu ?_ (by positivity))
    exact Finset.expect_nonneg fun a _ ↦ by unfold Feedback.Degree.bit; split <;> norm_num
  change 2 * (b:ℝ) * Feedback.Degree.mass err ≤ 1 at hc
  linarith

theorem close_image_of_cover (s : Secret k) (g A : Secret k → Secret k)
    (b d r' : ℕ) (ha : ∀ j, Feedback.Degree.Low d (fun a ↦ A a j)) (hb : 2^(d*r') ≤ b)
    (C : Finset (Secret k)) (hs : A s ∈ C) (hc : C.card ≤ 2^r')
    (bad : Secret k → Bool) (he : 2 * (b:ℝ) * Feedback.Degree.mass bad ≤ 1)
    (h : ∀ a, bad a = false → A a ∈ C ∧ (A a = A s → Exceptional k (g a) s)) :
    CloseImage k s g b := by
  refine ⟨A,d,r',ha,hb,C.erase (A s),(Finset.card_erase_lt_of_mem hs).trans_le hc,
    Finset.notMem_erase _ _,?_⟩
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) he
  apply Finset.expect_le_expect
  intro a _
  cases hm : bad a
  · obtain ⟨hu,hx⟩ := h a hm
    by_cases hv : A a = A s
    · simp [Feedback.Degree.bit,hx hv]
    simp [Feedback.Degree.bit,Finset.mem_erase.mpr ⟨hv,hu⟩]
  simp only [Feedback.Degree.bit,ite_true]
  split <;> norm_num

theorem close_image_of_approximation (s : Secret k) (g A : Secret k → Secret k)
    (b d r' : ℕ) (ha : ∀ j, Feedback.Degree.Low d (fun a ↦ A a j)) (hb : 2^(d*r') ≤ b)
    (hs : g s = s) (ht : A s = g s) (C : Finset (Secret k)) (hc : C.card ≤ 2^r')
    (hy : A s ∈ C) (bad : Secret k → Bool) (he : 2 * (b:ℝ) * Feedback.Degree.mass bad ≤ 1)
    (h : ∀ a, bad a = false → A a ∈ C ∧ Exceptional k (g a) (A a)) :
    CloseImage k s g b := by
  apply close_image_of_cover k s g A b d r' ha hb C hy hc bad he
  intro a hx
  obtain ⟨hu,hv⟩ := h a hx
  exact ⟨hu,fun hz ↦ by rwa [hz,ht,hs] at hv⟩

theorem close_image_of_few (s : Secret k) (g : Secret k → Secret k)
    (b d r' : ℕ) (ha : ∀ j, Feedback.Degree.Low d (fun a ↦ g a j)) (hb : 2^(d*r') ≤ b)
    (hs : g s = s) (hc : (Finset.univ.image g).card ≤ 2^r') :
    CloseImage k s g b := by
  refine close_image_of_approximation k s g g b d r' ha hb hs rfl _ hc
    (Finset.mem_image_of_mem _ (Finset.mem_univ s)) (fun _ ↦ false) ?_ ?_
  · simp [Feedback.Degree.mass,Feedback.Degree.bit]
  intro a _
  refine ⟨Finset.mem_image_of_mem _ (Finset.mem_univ a),?_⟩
  have hu := mul_le_mul_of_nonneg_left (native_growth k) (Nat.cast_nonneg (α := ℝ) N)
  simpa [Exceptional,overlap_distance,sq] using hu

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
