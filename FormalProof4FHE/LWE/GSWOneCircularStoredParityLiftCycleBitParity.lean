import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftCycleBitRecovery

/-! # Parity of prediction errors on a set of coordinates -/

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


def matchSign (a b : Bool) : ℝ := if a = b then 1 else -1

def wordSign (u t : ↥S → Bool) := ∏ i, matchSign (u i) (t i)

theorem sign_sum (h : S.Nonempty) (u : ↥S → Bool) :
    ∑ t, wordSign k S u t = 0 := by
  unfold wordSign
  rw [← Fintype.prod_sum (fun i b ↦ matchSign (u i) b)]
  obtain ⟨j,hj⟩ := h
  refine Finset.prod_eq_zero (Finset.mem_univ (⟨j,hj⟩ : ↥S)) ?_
  rw [Fintype.sum_bool]
  cases u ⟨j,hj⟩ <;> norm_num [matchSign]

theorem abs_sign (u t : ↥S → Bool) : |wordSign k S u t| = 1 := by
  rw [wordSign,Finset.abs_prod]
  exact Finset.prod_eq_one (fun i _ ↦ by unfold matchSign; split <;> simp)

noncomputable def errChar (x : X) : ℝ :=
  ∏ i ∈ S, matchSign (f (save x.2) i) (x.1 i)

theorem err_eq (x : X) :
    errChar k f S x = wordSign k S (takeBits k S (f (save x.2))) (takeBits k S x.1) :=
  (Finset.prod_attach S (fun i ↦ matchSign (f (save x.2) i) (x.1 i))).symm

noncomputable def wordBias (u t : ↥S → Bool) := sliceGap k (agree k f S u) S t

theorem parity_law (h : S.Nonempty) :
    expectation 𝒯 (errChar k f S) =
      ∑ u, ∑ t, wordSign k S u t * wordBias k f S u t := by
  have he (u : ↥S → Bool) :
      (∑ t, wordSign k S u t * wordBias k f S u t) =
      expectation 𝒯 (fun x ↦ wordSign k S u (takeBits k S x.1) *
        readout k (agree k f S u) x.2) := by
    simp only [wordBias,slice_law,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,
      sign_sum k S h,zero_mul,sub_zero]
    simp_rw [← expectation_const_mul]
    rw [← sum_expect 𝒯 (fun x t ↦ wordSign k S u t * (if takeBits k S x.1 = t
      then readout k (agree k f S u) x.2 else 0))]
    simp [mul_ite]
  simp_rw [he]
  rw [← sum_expect 𝒯 (fun x u ↦ wordSign k S u (takeBits k S x.1) *
    readout k (agree k f S u) x.2)]
  apply congrArg (expectation _)
  funext x
  simp [err_eq,agree_read,mul_ite]

theorem parity_bound (h : S.Nonempty) (ε : ℝ) (he : ∀ u t, |wordBias k f S u t| ≤ ε) :
    |expectation 𝒯 (errChar k f S)| ≤ (2:ℝ)^S.card * (2^S.card * ε) := by
  rw [parity_law k f S h]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hc : (Finset.univ : Finset (↥S → Bool)).card = 2^S.card := by simp
  have hu (u : ↥S → Bool) :
      |∑ t, wordSign k S u t * wordBias k f S u t| ≤ 2^S.card * ε := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simp only [abs_mul,abs_sign,one_mul]
    simpa only [Finset.sum_const,hc,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] using
      Finset.sum_le_sum (s := Finset.univ) (fun t _ ↦ he u t)
  simpa only [Finset.sum_const,hc,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] using
    Finset.sum_le_sum (s := Finset.univ) (fun u _ ↦ hu u)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
