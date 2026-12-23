import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftCycleProbeDense

/-! # Negligibility for polynomial Walsh projections of arbitrary width -/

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

open Filter
open scoped Topology

variable (F : ∀ j, Guess j) (hf : ∀ j i, Builds (wires j) {fun v ↦ F j v i} (B.eval j))
    (plans : ∀ j, Feedback.Plan j) (E' : ∀ j, Sample j → Prop)

def DenseFiltered : Prop :=
  ∀ d : ℕ, ∃ P : Polynomial ℕ, ∀ j, ∃ (m' : ℕ) (freq : Fin m' → Finset (Fin (dimension j))),
    m' ≤ P.eval j ∧ Function.Injective freq ∧
    Captures j m' (F j) (plans j) (kernelTerm j m' freq) d (E' j)

theorem weight_uniform (b : Polynomial ℕ) (hard : Hard dimension) :
    ∃ ε : ℕ → ℝ, (∀ j, 0 ≤ ε j) ∧ negligible (fun j ↦ ENNReal.ofReal (ε j)) ∧
      ∀ j, WeightBound j (b.eval j) (ε j) := by
  obtain ⟨ε,he,h⟩ := Slice.simultaneous hard b
  refine ⟨ε,?_,he,h⟩
  intro j
  exact (abs_nonneg _).trans
    (h j _ (point_mix j ((Builds.constant _ true).budget (Nat.zero_le _))) [] (by simp) 0)

include hl hf in
theorem dense_precision (h : DenseFiltered F plans E') (d : ℕ) :
    ∃ g : ℕ → ℝ, (∀ j, 0 ≤ g j) ∧ negligible (fun j ↦ ENNReal.ofReal (g j)) ∧
      ∀ᶠ j in atTop, portion j (E' j) ≤ g j + 4 * ((2*(d:ℝ)+1)^2)^d / ((j:ℝ)+1)^d := by
  obtain ⟨P,hw⟩ := h d
  obtain ⟨ε,hp,he,hb⟩ := weight_uniform (testSize B d) hl
  let A := P * size^d
  have hu := scaled (Polynomial.C 4) (scaled A (scaled A
    (scaled (Polynomial.C 2) (scaled (size+1) he))))
  refine ⟨_,?_,hu,?_⟩
  · intro j
    have := hp j
    positivity
  filter_upwards [eventually_ge_atTop 7] with j hj
  obtain ⟨m',w,hm,hi,ht⟩ := hw j
  have hb' := hb j
  rw [size_test] at hb'
  have hg := dense_square j B m' (F j) (plans j) w d (hf j) hj hb'
  let V' := (((P.eval j * dimension j^d : ℕ):ℝ))
  have h1 : ((m'*dimension j^d:ℕ):ℝ) ≤ V' := Nat.cast_le.mpr (Nat.mul_le_mul_right _ hm)
  simp only [A,Polynomial.eval_add,Polynomial.eval_one,Nat.cast_add,Nat.cast_one,Polynomial.eval_C,Polynomial.eval_mul,Polynomial.eval_pow,size_eq,
    Nat.cast_ofNat]
  have h0 := hp j
  apply energy_portion j m' (F j) (plans j) _ d _ (wave_contractive j _ w hi) ht _ (by positivity)
  refine hg.trans ?_
  exact mul_le_mul h1 (mul_le_mul h1 le_rfl
    (by positivity) (by positivity)) (by positivity) (by positivity)

include hl hf in
theorem dense_secure (h : DenseFiltered F plans E') :
    negligible (fun j ↦ ENNReal.ofReal (portion j (E' j))) := by
  rw [negligible_ofReal_iff (fun j ↦ portion_pos j (E' j))]
  intro b
  let d := b+1
  let c := 4 * ((2*(d:ℝ)+1)^2)^d
  obtain ⟨g,hp,he,hq⟩ := dense_precision hl B F hf plans E' h d
  have ht := (negligible_ofReal_iff hp).mp he b
  have hv : Tendsto (fun j : ℕ ↦ c / ((j:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono
      (fun j : ℕ ↦ show (j:ℝ) ≤ j + 1 by linarith) tendsto_natCast_atTop_atTop)
  have hj := ht.add hv
  rw [zero_add] at hj
  refine squeeze_zero' (Eventually.of_forall fun j ↦ mul_nonneg (by positivity)
    (portion_pos j _)) ?_ hj
  filter_upwards [hq] with j hj'
  refine (mul_le_mul_of_nonneg_left hj' (by positivity : (0:ℝ) ≤ (j:ℝ)^b)).trans ?_
  rw [mul_add]
  refine add_le_add le_rfl ?_
  change (j:ℝ)^b * (c / ((j:ℝ)+1)^(b+1)) ≤ c / ((j:ℝ)+1)
  rw [pow_succ,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have hx := pow_le_pow_left₀ (by positivity) (show (j:ℝ) ≤ j+1 by linarith) b
  convert mul_le_mul_of_nonneg_right hx (by unfold c; positivity : 0 ≤ c * (j+1)) using 1 <;> ring

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
