import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftCycleProbeCompress

/-! # Simultaneous agreement bounds along the entire iteration -/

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

variable (t b : ℕ)

def Escapes (x : X) :=
  2 * (b:ℝ) * totalAlignment k f plan t x < 1

theorem escapes_excludes (x : X) (hx : Escapes k f plan t b x) (z : ℕ) (hz : z ≤ t) :
    ¬CloseImage k x.1 ((Feedback.Basin.update k plan f x)^[z]) b := by
  intro h
  exact (not_le.mpr hx) ((close_image_lower k _ _ _ h).trans
    (mul_le_mul_of_nonneg_left (alignment_le k f plan hz x) (by positivity)))

theorem escapes_many (x : X) (hx : Escapes k f plan t b x) (z : ℕ) (hz : z ≤ t)
    (hs : f (original k x) = x.1) (d r' : ℕ) (hb : 2^(d*r') ≤ b)
    (hlow : ∀ i, Feedback.Degree.Low d (fun a ↦ (Feedback.Basin.update k plan f x)^[z] a i)) :
    2^r' < (Finset.univ.image ((Feedback.Basin.update k plan f x)^[z])).card := by
  have hp : Feedback.Basin.update k plan f x x.1 = x.1 :=
    (Feedback.Basin.correct k plan f x).trans hs
  by_contra! hc
  exact escapes_excludes k f plan t b x hx z hz
    (close_image_of_few k _ _ b d r' hlow hb (Function.iterate_fixed hp z) hc)

theorem escape_cost :
    portion k (fun x ↦ ¬ Escapes k f plan t b x) ≤
      2 * (b:ℝ) * expectation src (totalAlignment k f plan t) := by
  rw [portion,← expectation_const_mul]
  apply Span.mono_E
  intro x
  split
  next h => exact le_of_not_gt h
  have ht : 0 ≤ totalAlignment k f plan t x :=
    (aligned_pos k x.1 ((Feedback.Basin.update k plan f x)^[t])).trans
      (alignment_le k f plan (le_refl t) x)
  positivity

variable (F : ∀ j, Guess j) (hf : ∀ j i, Builds (wires j) {fun v ↦ F j v i} (B.eval j))
    (plans : ∀ j, Feedback.Plan j) (P L : Polynomial ℕ)

include hl hf in
theorem escape_secure :
    negligible (fun j ↦ ENNReal.ofReal (portion j
      (fun x ↦ ¬ Escapes j (F j) (plans j) (P.eval j) (L.eval j) x))) := by
  refine negligible_of_le ?_ (scaled (Polynomial.C 2 * L) (alignment_secure hl B F hf plans P))
  intro j
  rw [Polynomial.eval_mul,Polynomial.eval_C,Nat.cast_mul,Nat.cast_ofNat]
  exact ENNReal.ofReal_le_ofReal (escape_cost j _ _ _ _)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
