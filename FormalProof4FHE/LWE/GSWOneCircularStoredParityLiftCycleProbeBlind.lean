import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftCycleProbeSquare

/-! # Uniform second moment of a contractive filter -/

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

variable (w : Fin m → Secret k → Secret k → ℝ) (d : ℕ)

def Contractive : Prop :=
  ∀ h : Secret k → ℝ, (expectation blind fun s ↦ (applyProbe k m w h s)^2) ≤
    expectation blind fun s ↦ (h s)^2

theorem uniform_cancel (u : ↥S → Bool) (h : S.Nonempty) :
    (expectation blind fun s ↦ wordSign k S u (takeBits k S s)) = 0 := by
  have he (s : Secret k) : wordSign k S u (takeBits k S s) =
      ∑ t, wordSign k S u t * (if takeBits k S s = t then (1:ℝ) else 0) := by
    simp [mul_ite]
  simp_rw [he,sum_expect,expectation_const_mul,uniform_word]
  rw [← Finset.sum_mul,sign_sum k S h,zero_mul]

theorem uniform_power (a : Batch k) :
    (expectation blind fun t ↦ (overlap k (f (save a)) t ^ d)^2) ≤
      ((2*(d:ℝ)+1)^2 * N)^d := by
  let p := (fun s : Secret k ↦ (s,a)) <$> blind
  have h : SmallParity k f p (2*d) 0 := by
    intro s hs _
    rw [show p = (fun t : Secret k ↦ (t,a)) <$> blind from rfl,expectation_map]
    simp only [err_eq,uniform_cancel k s _ hs,abs_zero,le_refl]
  have hu := even_moment k f p d 0 le_rfl h
  simp only [p,expectation_map,margin_eq,mul_zero,add_zero] at hu
  simpa only [← pow_mul,mul_comm d 2] using hu

theorem uniform_probe (t : Secret k) :
    mean k (fun a ↦ (probePower k f plan d a t)^2) =
    mean k (fun a ↦ (overlap k (f (save a)) t ^ d)^2) := by
  rw [mean,mean,SquaredBias.expectation_uniform_eq_sum_div,SquaredBias.expectation_uniform_eq_sum_div]
  refine congrArg (fun x : ℝ ↦ x / _) ?_
  refine Fintype.sum_equiv (Equiv.addRight (Feedback.delta k plan t, (0 : Body k))) _ _ ?_
  rintro ⟨a,b⟩
  simp [probePower,answer,Feedback.step,Feedback.query,unpack,readView_storeTranscript,
    Equiv.coe_addRight]

theorem uniform_square (hc : Contractive k m w) :
    (expectation blind fun s ↦ mean k (fun a ↦ (probeValue k m f plan w d s a)^2)) ≤
      ((2*(d:ℝ)+1)^2 * N)^d := by
  unfold mean probeValue
  rw [Public.swap]
  apply le_trans (Span.mono_E _ fun a ↦ hc (probePower k f plan d a))
  rw [Public.swap]
  change (expectation blind fun t ↦ mean k (fun a ↦ (probePower k f plan d a t)^2)) ≤ _
  simp_rw [uniform_probe]
  unfold mean
  rw [Public.swap,← expectation_const ($ᵗ Batch k) (((2*(d:ℝ)+1)^2 * N)^d)]
  exact Span.mono_E _ fun a ↦ uniform_power k f d a

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
