import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftCycleBitReturn

/-! # A necessary rank bound for the raw answers on a single key -/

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


noncomputable def overlapMatrix (v : View k) (z : Arr) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ overlap k (shiftedGuess k f (z j - z i) v) (shiftedGuess k f 0 v)

theorem overlap_diag (v : View k) (z : Arr) (i : Fin m) :
    overlapMatrix k m f v z i i = N := by
  simp [overlapMatrix,overlap,matchSign]

theorem per_key_rank (v : View k) (z : Arr) (hv : Good k f v 0)
    (hn : ¬NearPair k m f f v z) :
    m * N ≤ 2 * (overlapMatrix k m f v z).rank * (N + m * (k+1)) := by
  by_cases hm : m = 0
  · simp [hm]
  have he (i j : Fin m) (h : i ≠ j) :
      overlapMatrix k m f v z i j ^ 2 ≤ (N:ℝ) * ((k:ℝ)+1) :=
    le_of_not_ge fun h' ↦ hn ⟨i,j,h,hv,h'⟩
  have hu := near_rank m (overlapMatrix k m f v z) _ _ (overlap_diag k m f v z) he
    (by positivity)
  have hpos : 0 < (m:ℝ) * N := mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm))
    (Nat.cast_pos.mpr (NeZero.pos N))
  have ht : (m:ℝ)*N ≤ 2 * ((overlapMatrix k m f v z).rank:ℝ) * (N + (m:ℝ)*(k+1)) := by
    apply le_of_mul_le_mul_left _ hpos
    convert hu using 1 <;> ring
  exact_mod_cast ht

noncomputable def orderPoly : Polynomial ℕ := Polynomial.C 2 * (Polynomial.X+1)^4

theorem order_scale : orderPoly.eval k * (k+1) = N := by
  change orderPoly.eval k * (k+1) = 2 * (k+1)^5 * 1
  simp [orderPoly,pow_succ,mul_assoc]

theorem quarter_rank (v : View k) (z : Arr) (hv : Good k f v 0)
    (hn : ¬NearPair k m f f v z) (hm : m = orderPoly.eval k) :
    m ≤ 4 * (overlapMatrix k m f v z).rank := by
  have h := per_key_rank k m f v z hv hn
  rw [show m * (k+1) = N by rw [hm,order_scale]] at h
  apply Nat.le_of_mul_le_mul_right _ (NeZero.pos N)
  convert h using 1
  ring

noncomputable def lowScore := expectation K fun v ↦ expectation ν fun z ↦
  if Good k f v 0 ∧ 4 * (overlapMatrix k m f v z).rank < m then (1:ℝ) else 0

theorem low_le (hm : m = orderPoly.eval k) : lowScore k m f ≤ nearMass k m f f := by
  apply Span.mono_E
  intro v
  apply Span.mono_E
  intro z
  split
  next h =>
    have hn : NearPair k m f f v z := by
      by_contra he
      exact h.2.not_ge (quarter_rank k m f v z h.1 he hm)
    rw [ite_eq_left hn]
  split <;> norm_num

variable (F : ∀ j, Guess j) (hf : ∀ j i, Builds (wires j) {fun v ↦ F j v i} (B.eval j))

include hl hf in
theorem low_score_secure :
    negligible (fun j ↦ ENNReal.ofReal (lowScore j (orderPoly.eval j) (F j))) :=
  negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (low_le j _ _ rfl))
    (near_secure hl B F F hf orderPoly)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
