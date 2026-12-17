import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftCycleProbeSecurity

/-! # Orthogonality of parity signs and contraction of a frequency projection -/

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

noncomputable def wave (s : Secret k) : ℝ := ∏ i ∈ S, matchSign false (s i)

theorem wave_word (s : Secret k) :
    wave k S s = wordSign k S (fun _ ↦ false) (takeBits k S s) :=
  (Finset.prod_attach S (fun i ↦ matchSign false (s i))).symm

theorem wave_abs (s : Secret k) : |wave k S s| = 1 := by
  rw [wave_word,abs_sign]

variable (a : Finset (Fin (dimension k)))

theorem wave_cross (s : Secret k) :
    wave k S s * wave k a s = wave k (oddSet k S a) s :=
  cross_law k (fun _ _ ↦ false) S a (s,0)

theorem wave_orthogonal :
    (expectation blind fun s ↦ wave k S s * wave k a s) = if S = a then 1 else 0 := by
  simp_rw [wave_cross]
  by_cases h : S = a
  · subst a
    simp [oddSet,wave,expectation_const]
  rw [ite_eq_right h]
  simp_rw [wave_word]
  exact uniform_cancel _ _ _ (odd_nonempty _ _ _ h)

variable (freq : Fin m → Finset (Fin (dimension k)))

noncomputable def kernelTerm (i : Fin m) (t s : Secret k) :=
  wave k (freq i) s * wave k (freq i) t

theorem term_local (l : ℕ) (h : ∀ i, (freq i).card ≤ l) (i : Fin m) (t : Secret k) :
    LocalSign k (kernelTerm k m freq i t) l := by
  refine ⟨freq i,h i,fun u ↦ wordSign k (freq i) (fun _ ↦ false) u *
    wave k (freq i) t,?_,?_⟩
  · intro u
    rw [abs_mul,abs_sign,wave_abs,one_mul]
  intro s
  exact congrArg (· * wave k (freq i) t) (wave_word k (freq i) s)

noncomputable def coefficient (h : Secret k → ℝ) :=
  expectation blind fun s ↦ wave k S s * h s

theorem fourier_sum (h : Secret k → ℝ) (s : Secret k) :
    applyProbe k m (kernelTerm k m freq) h s =
      ∑ i, wave k (freq i) s * coefficient k (freq i) h := by
  simp only [applyProbe,kernelTerm,Finset.sum_mul,sum_expect,coefficient,mul_assoc,
    expectation_const_mul]

theorem wave_recovered (hi : Function.Injective freq) (i : Fin m) :
    applyProbe k m (kernelTerm k m freq) (wave k (freq i)) = wave k (freq i) := by
  funext s
  rw [fourier_sum]
  simp [coefficient,wave_orthogonal,hi.eq_iff,mul_ite]

theorem symmetric_avg (h g : Secret k → ℝ) :
    (expectation blind fun s ↦ applyProbe k m (kernelTerm k m freq) h s * g s) =
      expectation blind fun s ↦ h s * applyProbe k m (kernelTerm k m freq) g s := by
  unfold applyProbe
  simp_rw [mul_comm _ (g _),← expectation_const_mul]
  conv_lhs => rw [Public.swap]
  apply congrArg (expectation _)
  funext s
  apply congrArg (expectation _)
  funext t
  simp only [kernelTerm]
  simp_rw [mul_comm (wave k _ s) (wave k _ t)]
  ring

theorem repeated_avg (hi : Function.Injective freq) (h : Secret k → ℝ) :
    let L := applyProbe k m (kernelTerm k m freq)
    L (L h) = L h := by
  dsimp only
  funext s
  rw [fourier_sum]
  have he (i : Fin m) :
      coefficient k (freq i) (applyProbe k m (kernelTerm k m freq) h) =
        coefficient k (freq i) h := by
    unfold coefficient
    rw [← symmetric_avg,wave_recovered k m freq hi]
  simp_rw [he]
  exact (fourier_sum _ _ _ _ _).symm

theorem wave_contractive (hi : Function.Injective freq) :
    Contractive k m (kernelTerm k m freq) := by
  intro h
  let L := applyProbe k m (kernelTerm k m freq)
  have he : (expectation blind fun s ↦ (L h s)^2) =
      expectation blind fun s ↦ L h s * h s := by
    simp only [sq]
    unfold L
    rw [← symmetric_avg,repeated_avg k m freq hi]
  have ht (s : Secret k) : 2 * (L h s * h s) ≤ (h s)^2 + (L h s)^2 := by
    nlinarith [sq_nonneg (h s - L h s)]
  have hu := Span.mono_E blind ht
  rw [expectation_add,expectation_const_mul,← he] at hu
  change (expectation blind fun s ↦ (L h s)^2) ≤ _
  linarith

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
