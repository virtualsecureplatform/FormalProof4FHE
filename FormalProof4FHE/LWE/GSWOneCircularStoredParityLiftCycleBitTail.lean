import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftCycleBitMoment

/-! # Concentration of Hamming distance under small parity bias -/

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


noncomputable def overlap (s t : Secret k) := ∑ i, matchSign (s i) (t i)

theorem overlap_distance (s t : Secret k) :
    overlap k s t = (N:ℝ) - 2 * ((Finset.univ.filter (fun i ↦ s i ≠ t i)).card:ℝ) := by
  have he (i : I) : matchSign (s i) (t i) = 1 - 2 * (if s i ≠ t i then (1:ℝ) else 0) := by
    by_cases h : s i = t i <;> norm_num [matchSign,h]
  simp only [overlap,he,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_filter,
    Finset.sum_const,nsmul_eq_mul,mul_one,Finset.card_univ,Fintype.card_fin]

theorem margin_eq (x : X) : margin k f x = overlap k (f (save x.2)) x.1 := by
  simp [margin,overlap,errChar]

def Exceptional (s t : Secret k) : Prop :=
  (N:ℝ) * ((k:ℝ)+1) ≤ (overlap k s t)^2

variable (p : ProbComp (Sample k))

noncomputable def tailMass :=
  expectation p fun x ↦ if Exceptional k (f (save x.2)) x.1 then (1:ℝ) else 0

theorem tail_nonneg : 0 ≤ tailMass k f p := by
  unfold tailMass expectation
  refine Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ?_
  dsimp only
  split <;> norm_num

theorem tail_bound (d : ℕ) (ε : ℝ) (hp : 0 ≤ ε)
    (hq : SmallParity k f p (2*d) ε) :
    tailMass k f p ≤ (N:ℝ)^(2*d) * ε + ((2*(d:ℝ)+1)^2)^d / ((k:ℝ)+1)^d := by
  have hu : (1:ℝ) ≤ (N:ℝ)*((k:ℝ)+1) := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast NeZero.pos N) (by simp)
  have ht := one_le_pow₀ hu (n := d)
  apply le_of_mul_le_mul_left _ (lt_of_lt_of_le zero_lt_one ht)
  refine le_trans ?_ ((even_moment k f p d ε hp hq).trans ?_)
  · rw [tailMass,← expectation_const_mul]
    apply Span.mono_E
    intro x
    rw [margin_eq]
    split
    next h =>
      rw [mul_one]
      exact pow_le_pow_left₀ (by positivity) h d
    rw [mul_zero]
    positivity
  rw [mul_add,add_comm]
  refine add_le_add (le_mul_of_one_le_left (by positivity) ht) ?_
  rw [mul_pow,mul_pow (N:ℝ) ((k:ℝ)+1),mul_assoc, mul_div_cancel₀ _ (by positivity)]
  exact le_of_eq (mul_comm _ _)

open Filter
open scoped Topology
variable (F : ∀ j, Guess j) (law : ∀ j, ProbComp (Sample j))

def Flat : Prop :=
  ∀ d : ℕ, ∃ ε : ℕ → ℝ, (∀ j, 0 ≤ ε j) ∧ negligible (fun j ↦ ENNReal.ofReal (ε j)) ∧
    ∀ j, SmallParity j (F j) (law j) d (ε j)

theorem tail_secure (h : Flat F law) :
    negligible (fun j ↦ ENNReal.ofReal (tailMass j (F j) (law j))) := by
  rw [negligible_ofReal_iff (fun j ↦ tail_nonneg j (F j) (law j))]
  intro b
  let d := b+1
  let c := ((2*(d:ℝ)+1)^2)^d
  obtain ⟨ε,hp,he,hq⟩ := h (2*d)
  have hu : negligible (fun j ↦ ENNReal.ofReal ((dimension j:ℝ)^(2*d) * ε j)) := by
    simpa only [Polynomial.eval_pow,size_eq,Nat.cast_pow] using scaled (size^(2*d)) he
  have ht := (negligible_ofReal_iff (fun j ↦ mul_nonneg (by positivity) (hp j))).mp hu b
  have hv : Tendsto (fun j : ℕ ↦ c / ((j:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono
      (fun j : ℕ ↦ show (j:ℝ) ≤ j + 1 by linarith) tendsto_natCast_atTop_atTop)
  have hj := ht.add hv
  rw [zero_add] at hj
  refine squeeze_zero' (Eventually.of_forall fun j ↦ mul_nonneg (by positivity)
    (tail_nonneg j _ _)) (Eventually.of_forall fun j ↦ ?_) hj
  refine (mul_le_mul_of_nonneg_left (tail_bound j _ _ d _ (hp j) (hq j))
    (by positivity : (0:ℝ) ≤ (j:ℝ)^b)).trans ?_
  rw [mul_add]
  refine add_le_add le_rfl ?_
  change (j:ℝ)^b * (c / ((j:ℝ)+1)^(b+1)) ≤ c / ((j:ℝ)+1)
  rw [pow_succ,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have hx := pow_le_pow_left₀ (by positivity) (show (j:ℝ) ≤ j+1 by linarith) b
  convert mul_le_mul_of_nonneg_right hx (by unfold c; positivity : 0 ≤ c * (j+1)) using 1 <;> ring

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
