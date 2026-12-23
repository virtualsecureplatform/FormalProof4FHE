import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftCycleBitArrayFit

/-! # Mean error on genuine batches at equal and independent endpoints -/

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


noncomputable def lossAt (j : I) (u : LeftFn) (v : RightFn) (w y : Y) :=
  expectation 𝒯 fun x ↦ |matchSign (shiftedGuess k f (y-w) (save x.2) j)
    (x.1 j) - u x w ⬝ᵥ v y|

def MeanFit (ε : ℝ) (j : I) : Prop :=
  ∃ (u : LeftFn) (v : RightFn), (∀ x w y, |u x w ⬝ᵥ v y| ≤ 1) ∧
    (expectation μ fun w ↦ lossAt k r f j u v w w) ≤ ε ∧
    (expectation μ fun w ↦ expectation μ (lossAt k r f j u v w)) ≤ ε

theorem mean_sample (hm : 2 ≤ m) (ε : ℝ) (h : ∀ j ∈ S, MeanFit k r f ε j) :
    ∃ e : (Fin m → Edges k) → ℝ, (∀ z, 0 ≤ e z) ∧
      (expectation ν e ≤ ((S.card*(m*m):ℕ):ℝ) * ε) ∧
      ∀ z j, j ∈ S → ApproxBit k m r f z (e z) j := by
  choose u v hu ha hb using fun j : ↥S ↦ h j.val j.property
  let g := fun (z : Arr) (j : ↥S) (a b : Fin m) ↦ lossAt k r f j.val (u j) (v j) (z a) (z b)
  have hp (z j a b) : 0 ≤ g z j a b := by
    unfold g lossAt expectation
    exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _)
  have he (j a b) : (expectation ν fun z ↦ g z j a b) ≤ ε := by
    by_cases hab : a = b
    · subst b
      exact (one_path k m hm a (fun w ↦ lossAt k r f j.val (u j) (v j) w w)).le.trans (ha j)
    exact (two_paths k m a b hab (lossAt k r f j.val (u j) (v j))).le.trans (hb j)
  let e := fun (z : Arr) ↦ ∑ j, ∑ a, ∑ b, g z j a b
  have h1 (z j a) : 0 ≤ ∑ b, g z j a b := Finset.sum_nonneg fun _ _ ↦ hp _ _ _ _
  have h2 (z j) : 0 ≤ ∑ a, ∑ b, g z j a b := Finset.sum_nonneg fun _ _ ↦ h1 _ _ _
  refine ⟨e,fun _ ↦ Finset.sum_nonneg fun _ _ ↦ h2 _ _,?_,?_⟩
  · unfold e
    simp_rw [sum_expect]
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,Fintype.card_coe,
      nsmul_eq_mul,Nat.cast_mul,mul_assoc] using
      Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦
        Finset.sum_le_sum (s := Finset.univ) (fun a _ ↦
          Finset.sum_le_sum (s := Finset.univ) (fun b _ ↦ he j a b)))
  intro z i hi
  let j : ↥S := ⟨i,hi⟩
  refine ⟨fun x a ↦ u j x (z a),fun b ↦ v j (z b),fun _ _ _ ↦ hu _ _ _ _,?_⟩
  intro a b
  change g z j a b ≤ e z
  exact (Finset.single_le_sum (fun t _ ↦ hp z j a t) (Finset.mem_univ b)).trans
    ((Finset.single_le_sum (fun t _ ↦ h1 z j t) (Finset.mem_univ a)).trans
      (Finset.single_le_sum (fun t _ ↦ h2 z t) (Finset.mem_univ j)))

variable (d : ℕ)

def price := (k+1)^d * (m * (d+d)) * (N * (m*m))

theorem mean_bound (hm : 2 ≤ m) (hs : 2*k ≤ S.card) (ε : ℝ) (hp : 0 ≤ ε)
    (h : ∀ j ∈ S, MeanFit k r f ε j) :
    1 ≤ fitChance k m r f d + (price k m d : ℝ) * ε := by
  obtain ⟨e,hn,he,hg⟩ := mean_sample k m r f S hm ε h
  have hc : S.card ≤ N := by simpa using Finset.card_le_univ S
  let c := ((k:ℝ)+1)^d * ((m:ℝ) * ((d+d:ℕ):ℝ))
  have ht : c * expectation ν e ≤ (price k m d : ℝ) * ε := by
    unfold price c
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_add k 1,Nat.cast_one,mul_assoc _ _ ε]
    exact mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.mul_le_mul_right _ hc)) hp)) (by positivity)
  apply le_trans _ (add_le_add (le_refl _) ht)
  rw [fitChance,← expectation_const_mul,← expectation_add]
  conv_lhs => rw [← expectation_const ν (1:ℝ)]
  apply Span.mono_E
  intro z
  split
  · exact le_add_of_nonneg_right (mul_nonneg (by unfold c; positivity : 0 ≤ c) (hn z))
  rename_i ha
  rw [zero_add]
  have hl : tolerance k d < (m:ℝ) * (((d+d:ℕ):ℝ) * e z) :=
    lt_of_not_ge fun h' ↦ ha ⟨S,e z,hs,hn z,h',hg z⟩
  rw [tolerance,div_lt_iff₀ (by positivity)] at hl
  have hf : (1:ℝ) ≤ d.factorial := by exact_mod_cast Nat.factorial_pos d
  unfold c
  exact hf.trans (by convert hl.le using 1; ring)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
