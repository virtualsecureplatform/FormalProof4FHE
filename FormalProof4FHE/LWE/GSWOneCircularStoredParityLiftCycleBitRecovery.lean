import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftCycleBitLength

/-! # Whole-secret recovery with separate features per output bit -/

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

variable (F : ∀ j, Guess j) (hf : ∀ j i, Builds (wires j) {fun v ↦ F j v i} (B.eval j))
    (hm : ∀ j, BitFeatures j r (F j))

include hl hf hm in
theorem bitwise_secure :
    negligible (fun j ↦ ENNReal.ofReal (wins j (F j))) := by
  have hn (j : ℕ) : 0 ≤ wins j (F j) := by
    rw [wins_target]
    unfold expectation
    refine Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ?_
    dsimp only
    split <;> norm_num
  rw [negligible_ofReal_iff hn]
  intro b
  obtain ⟨g,hg,hu,h⟩ := precision_bound hl B r F hf hm b
  have ht := (negligible_ofReal_iff hg).mp hu b
  have hs : Tendsto (fun j : ℕ ↦ 1 / ((j:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono
      (fun j : ℕ ↦ show (j:ℝ) ≤ j + 1 by linarith) tendsto_natCast_atTop_atTop)
  have hj := ht.add hs
  rw [zero_add] at hj
  refine squeeze_zero' (Eventually.of_forall fun j ↦ mul_nonneg (by positivity) (hn j))
    (Eventually.of_forall fun j ↦ ?_) hj
  refine (mul_le_mul_of_nonneg_left (h j) (by positivity : (0:ℝ) ≤ (j:ℝ)^b)).trans ?_
  rw [mul_add]
  refine add_le_add le_rfl ?_
  rw [pow_succ,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),mul_one,one_mul]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (show (j:ℝ) ≤ j+1 by linarith) b) (by positivity)

theorem bitwise_obstruction (failure : ¬Circular) :
    ¬Hard dimension ∨
      ∃ (P : Polynomial ℕ) (G : ∀ j, Guess j),
        (∀ j i, Builds (wires j) {fun v ↦ G j v i} (P.eval j)) ∧
        ¬negligible (fun j ↦ ENNReal.ofReal (wins j (G j))) ∧
        ∀ d : ℕ, ¬∀ j, BitFeatures j d (G j) := by
  by_cases hard : Hard dimension
  · right
    have hn := mt (circular_iff_oneWay hard).mpr failure
    unfold OneWay at hn
    push Not at hn
    obtain ⟨p,g,hg,hu⟩ := hn
    exact ⟨p,g,hg,hu,fun d h ↦ hu (bitwise_secure hard p d g hg h)⟩
  exact Or.inl hard

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
