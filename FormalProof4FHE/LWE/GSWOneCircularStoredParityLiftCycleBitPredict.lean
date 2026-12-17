import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftCycleBitShift

/-! # Reconstructing one error parity from shifted copies -/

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


noncomputable def offParity (z : Arr) (a b : Fin m) :=
  if a = b then 0 else |parityAt k f S (z b - z a)|

noncomputable def offTotal (z : Arr) := ∑ a, ∑ b, offParity k m f S z a b

theorem off_pos (z : Arr) (a b : Fin m) : 0 ≤ offParity k m f S z a b := by
  unfold offParity
  split <;> simp

noncomputable def spread := pairMean k (fun z ↦ |parityAt k f S z|)

theorem spread_pos : 0 ≤ spread k f S := by
  unfold spread pairMean expectation
  exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _))

theorem off_total_bound :
    expectation ν (offTotal k m f S) ≤ ((m*m:ℕ):ℝ) * spread k f S := by
  have hu (a b : Fin m) :
      (expectation ν fun z ↦ offParity k m f S z a b) ≤ spread k f S := by
    by_cases h : a = b
    · simp only [offParity,h,ite_true,expectation_const]
      exact spread_pos _ _ _
    simp only [offParity,ite_eq_right h]
    exact (two_paths k m _ _ h (fun u v ↦ |parityAt k f S (v-u)|)).le
  unfold offTotal
  simp_rw [sum_expect]
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_mul,mul_assoc] using
      Finset.sum_le_sum (s := Finset.univ) (fun a _ ↦
        Finset.sum_le_sum (s := Finset.univ) (fun b _ ↦ hu a b))

noncomputable def response (z : Arr) (x : X) (a b : Fin m) :=
  errChar k (shiftedGuess k f (z b - z a)) S x

def Predictable (ε : ℝ) (z : Arr) : Prop :=
  ∃ (a : Fin m) (c : Fin m → ℝ), c a = 1 ∧ (∀ b, |c b| ≤ 1) ∧
    (expectation 𝒯 fun x ↦ |∑ b, c b * response k m f S z x a b|) ≤ ε

theorem predictable_bound (ε : ℝ) (z : Arr) (h : Predictable k m f S ε z) :
    |expectation 𝒯 (errChar k f S)| ≤ ε + offTotal k m f S z := by
  obtain ⟨a,c,hc,hn,he⟩ := h
  let g := fun b ↦ c b * parityAt k f S (z b - z a)
  have hu : |∑ b, g b| ≤ ε := by
    apply le_trans _ he
    apply le_trans _ (abs_mean _ _)
    rw [sum_expect]
    simp only [expectation_const_mul]
    exact le_rfl
  have hv : |∑ b ∈ Finset.univ.erase a, g b| ≤ offTotal k m f S z := by
    have ht (i : Fin m) : 0 ≤ ∑ j, offParity k m f S z i j :=
      Finset.sum_nonneg fun _ _ ↦ off_pos _ _ _ _ _ _ _
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_
      (Finset.single_le_sum (fun i _ ↦ ht i) (Finset.mem_univ a)))
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a),
      show offParity k m f S z a a = 0 by simp [offParity],add_zero]
    apply Finset.sum_le_sum
    intro b hb
    rw [offParity,ite_eq_right (Ne.symm (Finset.mem_erase.mp hb).1)]
    unfold g
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hn b)
  have hw := (abs_sub (∑ b, g b) (∑ b ∈ Finset.univ.erase a, g b)).trans (add_le_add hu hv)
  rwa [Finset.sum_erase_eq_sub (Finset.mem_univ a),sub_sub_cancel,
    show g a = expectation 𝒯 (errChar k f S) by simp [g,hc,parity_origin]] at hw

noncomputable def predictableRate (ε : ℝ) :=
  expectation ν fun z ↦ if Predictable k m f S ε z then (1:ℝ) else 0

theorem predict_cost (ε : ℝ) (b : ℕ) (h : 1 ≤ (b:ℝ) * predictableRate k m f S ε) :
    |expectation 𝒯 (errChar k f S)| ≤ ε + (((b*(m*m):ℕ):ℝ) * spread k f S) := by
  have ht : (|expectation 𝒯 (errChar k f S)| - ε) * predictableRate k m f S ε ≤
      ((m*m:ℕ):ℝ) * spread k f S := by
    apply le_trans _ (off_total_bound k m f S)
    rw [predictableRate,← expectation_const_mul]
    apply Span.mono_E
    intro z
    split
    next hh =>
      rw [mul_one]
      linarith only [predictable_bound k m f S ε z hh]
    rw [mul_zero]
    exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ off_pos _ _ _ _ _ _ _
  have hn := spread_pos k f S
  by_cases he : |expectation 𝒯 (errChar k f S)| ≤ ε
  · exact he.trans (le_add_of_nonneg_right (by positivity))
  rw [← sub_le_iff_le_add',Nat.cast_mul]
  apply (le_mul_of_one_le_right (sub_nonneg.mpr (le_of_not_ge he)) h).trans
  rw [mul_left_comm,mul_assoc]
  exact mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
