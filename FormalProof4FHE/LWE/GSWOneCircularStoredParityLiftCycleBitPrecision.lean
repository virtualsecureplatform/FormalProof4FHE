import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftCycleBitMatrix

/-! # A singular approximation need only exist on a fraction of arrays -/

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

def Fits (ε : ℝ) (z : Arr) : Prop :=
  ∃ L : Matrix (Fin m) (Fin m) ℝ, L.rank < m ∧ distance k D i m z L ≤ ε

noncomputable def fitRate (ε : ℝ) :=
  expectation ν fun z ↦ if Fits k D i m ε z then (1:ℝ) else 0

theorem rate_bound (ε : ℝ) :
    (|forecast k i D - 1/2| - ε) * fitRate k D i m ε ≤ ((m*m:ℕ):ℝ) * pairBias k D i := by
  apply le_trans _ (spill_bound k D i m)
  rw [fitRate,← expectation_const_mul]
  apply Span.mono_E
  intro z
  split
  next h =>
    obtain ⟨L,hr,hd⟩ := h
    rw [mul_one]
    linarith only [rank_cost k D i m z L hr,hd]
  rw [mul_zero]
  exact spill_nonneg _ _ _ _ _

theorem fit_bound (ε : ℝ) (b : ℕ) (h : 1 ≤ (b:ℝ) * fitRate k D i m ε) :
    |forecast k i D - 1/2| ≤ ε + (((b*(m*m):ℕ):ℝ) * pairBias k D i) := by
  have hn := pair_bias_nonneg k D i
  by_cases he : |forecast k i D - 1/2| ≤ ε
  · exact he.trans (le_add_of_nonneg_right (by positivity))
  rw [← sub_le_iff_le_add',Nat.cast_mul]
  apply (le_mul_of_one_le_right (sub_nonneg.mpr (le_of_not_ge he)) h).trans
  rw [mul_left_comm,mul_assoc]
  exact mul_le_mul_of_nonneg_left (rate_bound k D i m ε) (Nat.cast_nonneg _)

def Compressible : Prop :=
  ∃ (P C : Polynomial ℕ) (ε : ℕ → ℝ),
    negligible (fun j ↦ ENNReal.ofReal (ε j)) ∧
    ∀ᶠ j in Filter.atTop, 1 ≤ ((C.eval j:ℕ):ℝ) * fitRate j (O j) (idx j) (P.eval j) (ε j)

include hl ho in
theorem prediction_of_fit (h : Compressible idx O) :
    negligible (fun j ↦ ENNReal.ofReal |forecast j (idx j) (O j) - 1/2|) := by
  obtain ⟨P,C,ε,he,hr⟩ := h
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add he
    (scaled (C*(P*P)) (pair_bias_secure idx O hl B ho)))
  filter_upwards [hr] with j hj
  simp only [Polynomial.eval_mul]
  exact ENNReal.ofReal_le_ofReal (fit_bound j _ _ _ _ _ hj)

theorem singleton_fit :
    fitRate k D i 1 |forecast k i D - 1/2| = 1 := by
  have he (z : Fin 1 → Edges k) : Fits k D i 1 |forecast k i D - 1/2| z := by
    refine ⟨0,by simp,?_⟩
    simp [distance,biasMatrix,bit_zero]
  simp only [fitRate,he,ite_true,expectation_const]

include hl ho in
theorem prediction_iff_fit :
    negligible (fun j ↦ ENNReal.ofReal |forecast j (idx j) (O j) - 1/2|) ↔ Compressible idx O := by
  refine ⟨fun h ↦ ⟨1,1,_,h,?_⟩,prediction_of_fit idx O hl B ho⟩
  exact Filter.Eventually.of_forall fun j ↦ by
    simp only [Polynomial.eval_one,Nat.cast_one,one_mul,singleton_fit,le_refl]

include hl in
theorem circular_iff_fit :
    Circular ↔ ∀ (P : Polynomial ℕ) (A : ∀ j, ViewObserver j), Small A P → Compressible idx A := by
  rw [Leakage.circular_iff idx hl]
  exact ⟨fun h P A ha ↦ (prediction_iff_fit idx A hl P ha).mp (h P A ha),
    fun h P A ha ↦ (prediction_iff_fit idx A hl P ha).mpr (h P A ha)⟩

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
