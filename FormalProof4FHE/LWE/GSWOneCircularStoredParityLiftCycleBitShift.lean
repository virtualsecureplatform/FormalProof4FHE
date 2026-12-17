import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftCycleBitKernel

/-! # Error parities after two independent translations -/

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


noncomputable def pairMean (g : Y → ℝ) :=
  expectation μ fun u ↦ expectation μ fun v ↦ g (v-u)

noncomputable def parityAt (z : Y) :=
  expectation 𝒯 (errChar k (shiftedGuess k f z) S)

theorem parity_origin : parityAt k f S 0 = expectation 𝒯 (errChar k f S) := by
  unfold parityAt
  apply congrArg (expectation _)
  funext x
  simp only [errChar,shiftedGuess,Correction.shifted,unpack,readView_storeTranscript,
    map_zero,Prod.mk_zero_zero,add_zero]

theorem pair_word (t : ↥S → Bool) {ε : ℝ}
    (h : ∀ w, averageGap k (moved k D w) (duration.eval k) ≤ ε) :
    pairMean k (fun z ↦ |sliceGap k (alter k z D) S t|) ≤ ε := by
  unfold pairMean
  rw [← expectation_const μ ε]
  apply Span.mono_E
  intro u
  simp only [isolate_word,translated_gap]
  apply le_trans (Span.mono_E _ fun v ↦ abs_mean _ _)
  rw [Public.swap,← expectation_const ($ᵗ AType) ε]
  exact Span.mono_E _ fun _ ↦ h _

theorem pair_parity (hs : S.Nonempty) {ε : ℝ}
    (h : ∀ u w, averageGap k (moved k (agree k f S u) w) (duration.eval k) ≤ ε) :
    pairMean k (fun z ↦ |parityAt k f S z|) ≤ (2:ℝ)^S.card * (2^S.card * ε) := by
  let g := fun z (u t : ↥S → Bool) ↦ |sliceGap k (alter k z (agree k f S u)) S t|
  have he (z : Y) : |parityAt k f S z| ≤ ∑ u, ∑ t, g z u t := by
    rw [parityAt,parity_law _ _ _ hs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ ↦ ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ ↦ ?_)
    rw [abs_mul,abs_sign,one_mul]
    exact le_rfl
  have hc : (Finset.univ : Finset (↥S → Bool)).card = 2^S.card := by simp
  unfold pairMean
  apply le_trans (Span.mono_E _ fun u ↦ Span.mono_E _ fun v ↦ he (v-u))
  simp_rw [sum_expect]
  simpa only [Finset.sum_const,hc,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,pairMean,g] using
    Finset.sum_le_sum (s := Finset.univ) (fun u _ ↦
      Finset.sum_le_sum (s := Finset.univ) (fun t _ ↦
        pair_word k (agree k f S u) S t (h u)))

variable (F : ∀ j, Guess j) (hf : ∀ j i, Builds (wires j) {fun v ↦ F j v i} (B.eval j))
    (d : ℕ)

include hl hf in
theorem parity_shifted (a : ∀ j, Finset (Fin (dimension j)))
    (hn : ∀ j, (a j).Nonempty) (hd : ∀ j, (a j).card ≤ d) :
    negligible (fun j ↦ ENNReal.ofReal (pairMean j (fun z ↦ |parityAt j (F j) (a j) z|))) := by
  let G := fun j (u : ↥(a j) → Bool) (w : Batch j) ↦
    averageGap j (moved j (agree j (F j) (a j) u) w) (duration.eval j)
  choose w _ hw using fun j u ↦ Finset.exists_max_image Finset.univ (G j u) Finset.univ_nonempty
  choose u _ hu using fun j ↦ Finset.exists_max_image Finset.univ
    (fun t ↦ G j t (w j t)) Finset.univ_nonempty
  have hs : Small (fun j ↦ agree j (F j) (a j) (u j)) (size * (B+1+1)) := by
    intro j
    simp only [Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_one,size_eq]
    exact agree_size _ _ _ _ _ (hf j)
  have he := average_secure _ _ hl _ (moved_small _ _ hs (fun j ↦ w j (u j))) enough
  let C' : Polynomial ℕ := Polynomial.C (2^d)
  refine negligible_of_le ?_ (scaled C' (scaled C' he))
  intro j
  apply ENNReal.ofReal_le_ofReal
  simp only [C',Polynomial.eval_C,Nat.cast_pow,Nat.cast_ofNat]
  have hp : 0 ≤ G j (u j) (w j (u j)) := by
    unfold G averageGap expectation
    exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _)
  refine (pair_parity j (F j) (a j) (hn j) (fun t y ↦
    (hw j t y (Finset.mem_univ _)).trans (hu j t (Finset.mem_univ _)))).trans ?_
  have hpow := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (hd j)
  exact mul_le_mul hpow (mul_le_mul_of_nonneg_right hpow hp) (mul_nonneg (by positivity) hp)
    (by positivity)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
