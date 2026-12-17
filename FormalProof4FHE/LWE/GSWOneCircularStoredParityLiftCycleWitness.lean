import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftCycleCollision

/-! # A witness for success on the genuine stored key -/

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

variable (f : Guess k)
local notation "src" => Correction.source k

local notation "μ" => path (direction k) (duration.eval k)
local notation "Δ" => Edges k
variable (hl : Hard dimension) (B : Polynomial ℕ) (F : ∀ j, Guess j)
    (hf : ∀ j i, Builds (wires j) {fun v ↦ F j v i} (B.eval j))

variable (m : ℕ)
local notation "A" => Fin m → Edges k
local notation "ν" => ProbComp.sampleIID m μ

variable {𝕜 : Type} [Field 𝕜] (L : Matrix (Edges k) (Edges k) 𝕜)

variable (x : View k) (b : ℕ)

noncomputable def returned :=
  expectation μ fun u ↦ expectation μ fun v ↦ credit k f x (v-u)

noncomputable def correctMass :=
  expectation μ fun u ↦ expectation μ fun v ↦ nz (L u v) * credit k f x (v-u)

/-- The field, matrix and its support can depend on the whole input. -/
def Witness : Prop :=
  ∃ (Y : Type) (_inst : Field Y) (M' : Matrix (Edges k) (Edges k) Y),
    M'.rank ≤ b ∧ 1 ≤ ((b:ℝ)+1) * diagMass k M' ∧
      jointMass k M' ≤ ((b:ℝ)+1) * correctMass k f M' x

theorem correct_le : correctMass k f L x ≤ returned k f x := by
  apply Span.mono_E
  intro u
  apply Span.mono_E
  intro v
  simp only [nz,credit]
  split_ifs <;> norm_num

theorem returned_nonneg : 0 ≤ returned k f x := by
  unfold returned expectation
  refine Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ?_
  refine Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ?_
  simp only [credit]
  split <;> norm_num

theorem returned_eq : expectation K (returned k f) = pairedCredit k f := by
  unfold returned pairedCredit
  rw [Public.swap]
  apply congrArg (expectation _)
  funext u
  rw [Public.swap]

def factor := (2*(b+1)^2)^2*(b+1)

theorem witness_bound (h : Witness k f x b) :
    1 ≤ (factor b:ℝ) * returned k f x := by
  obtain ⟨Y,inst,M',hr,hd,hc⟩ := h
  apply (collision k M' b hr hd).trans
  unfold factor
  push_cast
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (hc.trans (mul_le_mul_of_nonneg_left (correct_le k f M' x) (by positivity))) (by positivity)

noncomputable def unsupported := expectation K fun v ↦
  if Good k f v 0 ∧ ¬Witness k f v b then (1:ℝ) else 0

noncomputable def covered := expectation K fun v ↦
  if Good k f v 0 ∧ Witness k f v b then (1:ℝ) else 0

theorem covered_bound : covered k f b ≤ (factor b:ℝ) * pairedCredit k f := by
  rw [← returned_eq,← expectation_const_mul]
  apply Span.mono_E
  intro v
  split
  · rename_i h
    exact witness_bound k f v b h.2
  exact mul_nonneg (Nat.cast_nonneg _) (returned_nonneg _ _ _)

theorem partition :
    sisAt k f 0 = unsupported k f b + covered k f b := by
  rw [← at_origin,unsupported,covered,← expectation_add]
  apply congrArg (expectation _)
  funext v
  simp only [credit]
  split_ifs <;> simp_all

theorem unsupported_bounds : unsupported k f b ≤ sisAt k f 0 ∧
    sisAt k f 0 ≤ unsupported k f b + (factor b:ℝ)*pairedCredit k f := by
  constructor
  · rw [← at_origin]
    apply Span.mono_E
    intro v
    simp only [credit]
    split_ifs <;> simp_all
  rw [partition k f b]
  exact add_le_add le_rfl (covered_bound k f b)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
