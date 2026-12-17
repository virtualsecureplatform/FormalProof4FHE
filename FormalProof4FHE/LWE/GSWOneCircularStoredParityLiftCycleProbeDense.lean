import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftCycleProbeWeight

/-! # Squared projections onto arbitrary Walsh frequencies -/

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

theorem point_mix {b : ℕ} {a : View k → Bool} (h : Builds (wires k) {a} b) :
    Mixture (wires k) (fun v ↦ pure (a v)) b :=
  ⟨Unit,inferInstance,fun _ ↦ 1,fun _ ↦ a,fun _ ↦ zero_le_one,by simp,
    fun _ ↦ h,fun v ↦ by simp⟩

theorem dense_sign (hk : 7 ≤ k) {b : ℕ} {ε : ℝ} (hb : WeightBound k b ε)
    {g : Batch k → ℝ} (hg : SignedCost k b g) (c : ℝ) (hc : |c| = 1) :
    |probeGap k (fun s a ↦ c * wave k S s * g a)| ≤ 2 * (((N:ℝ)+1)*ε) := by
  obtain ⟨a,ha,he⟩ := hg
  let D' : ViewObserver k := fun v ↦ pure (a v)
  have hu (x : Batch k) : g x = 2 * readout k D' x - 1 := by
    rw [he]
    cases h : a (save x) <;> simp [readout,D',Sketch.accept,h]
    norm_num
  have hm : probeGap k (fun s x ↦ c * wave k S s * g x) =
      (c*2) * probeGap k (fun s x ↦ wave k S s * readout k D' x) := by
    unfold probeGap
    rw [← expectation_const_mul]
    congr 1
    funext x
    simp only [mean,hu,expectation_const_mul,SquaredBias.expectation_sub,expectation_const]
    ring
  rw [hm,abs_mul,abs_mul,hc,one_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact mul_le_mul_of_nonneg_left (wave_gap k D' S hk hb (point_mix k ha)) (by norm_num)

variable (freq : Fin m → Finset (Fin (dimension k))) (d : ℕ)
local notation "Idx" => Fin m × (Fin d → Fin (dimension k))
local notation "ker" => kernelTerm k m freq

variable (hf : ∀ j, Builds (wires k) {fun v ↦ f v j} (B.eval k))
  (hk : 7 ≤ k) {ε : ℝ} (hb : WeightBound k (squareSize d ((queryPoly B).eval k)) ε)

include hf hk hb in
theorem dense_term (t u : Secret k) (q r' : Idx) :
    |probeGap k (fun s a ↦ termAt k m f plan ker d t q s a * termAt k m f plan ker d u r' s a)| ≤
      2 * (((N:ℝ)+1)*ε) := by
  have ht := signed_mul k (monomial_signed k f plan d B hf t q.2)
    (monomial_signed k f plan d B hf u r'.2)
  have he := dense_sign k (oddSet k (freq q.1) (freq r'.1)) hk hb ht
    (wave k (freq q.1) t * wave k (freq r'.1) u) (by rw [abs_mul,wave_abs,wave_abs,one_mul])
  apply le_trans _ he
  apply le_of_eq
  congr 2
  funext s a
  simp only [termAt,kernelTerm,← wave_cross]
  ring

include hf hk hb in
theorem dense_square :
    |probeGap k (fun s a ↦ (probeValue k m f plan ker d s a)^2)| ≤
      ((m*N^d:ℕ):ℝ) * (((m*N^d:ℕ):ℝ) * (2 * (((N:ℝ)+1)*ε))) := by
  simp_rw [square_expansion,probe_avg]
  apply bounded
  intro t
  apply bounded
  intro u
  simp_rw [probe_sum]
  have hc : Fintype.card (Idx) = m*N^d := by simp
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hu (q : Idx) := (Finset.abs_sum_le_sum_abs
    (fun r' : Idx ↦ probeGap k (fun s a ↦ termAt k m f plan ker d t q s a *
      termAt k m f plan ker d u r' s a)) Finset.univ).trans
        (Finset.sum_le_sum fun r' _ ↦ dense_term k B m f plan freq d hf hk hb t u q r')
  simpa only [Finset.sum_const,Finset.card_univ,hc,nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun q _ ↦ hu q)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
