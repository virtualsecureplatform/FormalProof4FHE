import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftCycleProbeFeatures

/-! # The full guessing moment on ordinary binary LWE -/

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

variable (d : ℕ)
local notation "Seq" => Fin d → Fin (dimension k)

noncomputable def rawMoment (a : Batch k) :=
  expectation blind fun t ↦ (probePower k f plan d a t)^2

theorem raw_uniform :
    (expectation blind fun _ ↦ mean k (rawMoment k f plan d)) ≤
      ((2*(d:ℝ)+1)^2 * N)^d := by
  unfold rawMoment
  rw [expectation_const,mean,Public.swap]
  change (expectation blind fun t ↦ mean k (fun a ↦ (probePower k f plan d a t)^2)) ≤ _
  simp_rw [uniform_probe]
  unfold mean
  rw [Public.swap,← expectation_const ($ᵗ Batch k) (((2*(d:ℝ)+1)^2 * N)^d)]
  exact Span.mono_E _ fun a ↦ uniform_power k f d a

theorem raw_expand (a : Batch k) (t : Secret k) :
    (probePower k f plan d a t)^2 =
      ∑ i : Seq, ∑ j : Seq, monomialSign k f plan d t i a * monomialSign k f plan d t j a := by
  simp only [probePower,overlap,Fintype.sum_pow,sq,Finset.sum_mul,Finset.mul_sum,
    monomialSign,querySign]
  rw [Finset.sum_comm]

variable (hf : ∀ j, Builds (wires k) {fun v ↦ f v j} (B.eval k))
  (hk : 7 ≤ k) {ε : ℝ} (hb : WeightBound k (squareSize d ((queryPoly B).eval k)) ε)

include hf hk hb in
theorem raw_gap :
    |probeGap k (fun _ a ↦ rawMoment k f plan d a)| ≤
      ((N^d:ℕ):ℝ) * (((N^d:ℕ):ℝ) * (2 * (((N:ℝ)+1)*ε))) := by
  simp_rw [rawMoment,raw_expand,probe_avg]
  apply bounded
  intro t
  have ht (i j : Seq) :
      |probeGap k (fun _ a ↦ monomialSign k f plan d t i a * monomialSign k f plan d t j a)| ≤
        2 * (((N:ℝ)+1)*ε) := by
    have hs := signed_mul k (monomial_signed k f plan d B hf t i)
      (monomial_signed k f plan d B hf t j)
    simpa [wave] using dense_sign k ∅ hk hb hs 1 abs_one
  simp_rw [probe_sum]
  have hc : Fintype.card (Seq) = N^d := by simp
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hu (i : Seq) := (Finset.abs_sum_le_sum_abs
    (fun j : Seq ↦ probeGap k (fun _ a ↦ monomialSign k f plan d t i a *
      monomialSign k f plan d t j a)) Finset.univ).trans
        (Finset.sum_le_sum fun j _ ↦ ht i j)
  simpa only [Finset.sum_const,Finset.card_univ,hc,nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hu i)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
