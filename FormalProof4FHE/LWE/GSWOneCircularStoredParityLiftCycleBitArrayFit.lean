import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftCycleBitApprox

/-! # A common subsequence on which even approximate fits are rare -/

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


open Filter
open scoped Topology

variable (d : ℕ)

noncomputable def fitChance :=
  expectation ν fun z ↦ if ApproxArray k m r f d z then (1:ℝ) else 0

noncomputable def onLarge :=
  if largeWin k f d then fitChance k m r f d else 0

theorem onLarge_bound (hm : (r+1)^(d+d) < m) :
    onLarge k m r f d ≤ rare k m f d := by
  unfold onLarge fitChance rare
  by_cases h : largeWin k f d
  · rw [ite_eq_left h]
    apply Span.mono_E
    intro z
    split
    next ha => rw [ite_eq_left ⟨h,approx_rebuild k m r f d z hm ha⟩]
    split <;> norm_num
  simp [h,expectation_const]

noncomputable def lengthPoly (P : Polynomial ℕ) := (P+1)^(d+d)+1

theorem length_eval (P : Polynomial ℕ) :
    (lengthPoly d P).eval k = (P.eval k+1)^(d+d)+1 := by simp [lengthPoly]

variable (F : ∀ j, Guess j) (hf : ∀ j i, Builds (wires j) {fun v ↦ F j v i} (B.eval j))

include hl hf in
theorem array_rare (P : Polynomial ℕ) :
    negligible (fun j ↦ ENNReal.ofReal
      (onLarge j ((lengthPoly d P).eval j) (P.eval j) (F j) d)) := by
  refine negligible_of_le ?_ (rare_secure hl B d F hf (lengthPoly d P))
  intro j
  exact ENNReal.ofReal_le_ofReal (onLarge_bound _ _ _ _ _ (by rw [length_eval]; omega))

theorem eventually_small {g : ℕ → ℝ} (h : negligible (fun j ↦ ENNReal.ofReal (g j))) :
    ∀ᶠ j in atTop, g j < 1 := by
  have ht : negligible (fun j ↦ ENNReal.ofReal (max (g j) 0)) := by
    refine negligible_of_le ?_ h
    intro j
    rw [ENNReal.ofReal_max,ENNReal.ofReal_zero]
    exact max_le le_rfl bot_le
  have he := (negligible_ofReal_iff (fun j ↦ le_max_right (g j) 0)).mp ht 0
  filter_upwards [he.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with j hj
  exact lt_of_le_of_lt (le_max_left _ 0) (by simpa using hj)

def ArrayModels : Prop :=
  ∀ d' : ℕ, ∃ P C : Polynomial ℕ, ∀ᶠ j in atTop,
    1 ≤ ((C.eval j:ℕ):ℝ) * fitChance j ((lengthPoly d' P).eval j) (P.eval j) (F j) d'

include hl hf in
theorem array_secure (h : ArrayModels F) :
    negligible (fun j ↦ ENNReal.ofReal (wins j (F j))) := by
  by_contra hn
  obtain ⟨l,hf'⟩ := frequently_large F hn
  obtain ⟨P,C,hc⟩ := h l
  obtain ⟨j,hj,hu,hs⟩ := (hf'.and_eventually
    (hc.and (eventually_small (scaled C (array_rare hl B l F hf P))))).exists
  rw [onLarge,ite_eq_left hj] at hs
  exact hs.not_ge hu

theorem sampled_obstruction (failure : ¬Circular) :
    ¬Hard dimension ∨
      ∃ (B' : Polynomial ℕ) (G : ∀ j, Guess j) (l : ℕ),
        (∀ j i, Builds (wires j) {fun v ↦ G j v i} (B'.eval j)) ∧
        (∃ᶠ j in atTop, largeWin j (G j) l ∧
          3 * tolerance j l < Rows.kernelScore j (G j)) ∧
        ∀ P : Polynomial ℕ, negligible (fun j ↦ ENNReal.ofReal
          (onLarge j ((lengthPoly l P).eval j) (P.eval j) (G j) l)) := by
  by_cases hard : Hard dimension
  · right
    have hn := mt (circular_iff_oneWay hard).mpr failure
    unfold OneWay at hn
    push Not at hn
    obtain ⟨p,g,hg,hu⟩ := hn
    obtain ⟨l,he⟩ := frequently_large g hu
    refine ⟨p,g,l,hg,?_,array_rare hard p l g hg⟩
    apply (he.and_eventually (eventually_ge_atTop 3)).mono
    rintro j ⟨hj,hk⟩
    rw [← Rows.kernel_score]
    exact ⟨hj,lt_of_lt_of_le hj (Rows.comparison j hk g).1⟩
  exact Or.inl hard

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
