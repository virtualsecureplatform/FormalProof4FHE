import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftCycleBitPrecision

/-! # A shared set of translation features for one output bit -/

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

noncomputable def signalBit (x : X) (z : Y) :=
  readout k (alter k z D) x.2 - 1/2

def spin (x : X) : ℝ := if x.1 i then 1 else -1

theorem bit_law (z : Y) :
    bitBias k D i z = expectation 𝒯 fun x ↦ spin k i x * signalBit k D x z := by
  rw [bitBias,forecast,← expectation_const 𝒯 (1/2:ℝ),← SquaredBias.expectation_sub]
  apply congrArg (expectation _)
  funext x
  simp only [spin,signalBit]
  split <;> ring

variable (U' : Sample k → Edges k → Fin r → ℝ) (V' : Edges k → Fin r → ℝ)

noncomputable def featureError (u v : Y) :=
  expectation 𝒯 fun x ↦ |signalBit k D x (v-u) - U' x u ⬝ᵥ V' v|

noncomputable def weighted (u : Y) (a : Fin r) :=
  expectation 𝒯 fun x ↦ spin k i x * U' x u a

theorem weighted_law (u v : Y) :
    weighted k i r U' u ⬝ᵥ V' v =
      expectation 𝒯 (fun x ↦ spin k i x * (U' x u ⬝ᵥ V' v)) := by
  simp only [dotProduct,Finset.mul_sum,weighted]
  rw [sum_expect]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [mul_comm,← expectation_const_mul]
  apply congrArg (expectation _)
  funext x
  ring

theorem feature_bound (u v : Y) :
    |bitBias k D i (v-u) - weighted k i r U' u ⬝ᵥ V' v| ≤
      featureError k D r U' V' u v := by
  rw [bit_law,weighted_law,← SquaredBias.expectation_sub]
  apply (abs_mean _ _).trans
  apply Span.mono_E
  intro x
  rw [← mul_sub,abs_mul]
  simp [spin,apply_ite abs]

noncomputable def featureMatrix (z : Arr) : Matrix (Fin m) (Fin m) ℝ :=
  (Matrix.of (fun a ↦ weighted k i r U' (z a))) * (Matrix.of (fun a ↦ V' (z a)))ᵀ

theorem feature_rank (z : Arr) : (featureMatrix k i m r U' V' z).rank ≤ r := by
  unfold featureMatrix
  apply (Matrix.rank_mul_le_left _ _).trans
  exact Matrix.rank_le_card_width _ |>.trans (by simp)

theorem feature_cost (z : Arr) :
    distance k D i m z (featureMatrix k i m r U' V' z) ≤
      ∑ a, ∑ b, featureError k D r U' V' (z a) (z b) :=
  Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ feature_bound k D i r U' V' (z a) (z b)

/-- Accuracy is needed on equal endpoints and independent endpoints. -/
def Accurate (ε : ℝ) : Prop :=
  (expectation μ fun u ↦ featureError k D r U' V' u u) ≤ ε ∧
  (expectation μ fun u ↦ expectation μ fun v ↦ featureError k D r U' V' u v) ≤ ε

theorem model_bound (hm : 2 ≤ m) (hr : r < m) {ε : ℝ}
    (h : Accurate k D r U' V' ε) :
    |forecast k i D - 1/2| ≤ ((m*m:ℕ):ℝ) * (ε + pairBias k D i) := by
  have he (a b : Fin m) :
      (expectation ν fun z ↦ featureError k D r U' V' (z a) (z b)) ≤ ε := by
    by_cases hab : a = b
    · subst b
      exact (one_path k m hm a (fun u ↦ featureError k D r U' V' u u)).le.trans h.1
    exact (two_paths k m a b hab (featureError k D r U' V')).le.trans h.2
  have hd : (expectation ν fun z ↦ ∑ a, ∑ b, featureError k D r U' V' (z a) (z b)) ≤
      ((m*m:ℕ):ℝ)*ε := by
    simp_rw [sum_expect]
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      Nat.cast_mul,mul_assoc] using Finset.sum_le_sum (s := Finset.univ) (fun a _ ↦
        Finset.sum_le_sum (s := Finset.univ) (fun b _ ↦ he a b))
  rw [mul_add,← expectation_const ν |forecast k i D - 1/2|]
  apply le_trans _ (add_le_add hd (spill_bound k D i m))
  rw [← expectation_add]
  exact Span.mono_E _ fun z ↦ (rank_cost k D i m z _
    ((feature_rank k i m r U' V' z).trans_lt hr)).trans
      (add_le_add (feature_cost k D i m r U' V' z) le_rfl)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
