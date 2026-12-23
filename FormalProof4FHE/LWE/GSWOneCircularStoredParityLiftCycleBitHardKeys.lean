import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftCycleBitProfile

/-! # A per-key residual for the unchanged kernel problem -/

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


variable (g : Guess k) (b l : ℕ)

noncomputable def hardKeys := expectation K fun v ↦
  if Good k f v 0 ∧ ¬Witness k f v b ∧ (l:ℝ) * exceptionRate k m f g v < 1
    then (1:ℝ) else 0

theorem hard_keys_bounds :
    hardKeys k m f g b l ≤ Rows.score k f ∧
    Rows.score k f ≤ hardKeys k m f g b l +
      (covered k f b + (l:ℝ) * expectation K (exceptionRate k m f g)) := by
  rw [← genuine_score,← at_origin,hardKeys,covered,← expectation_const_mul,
    ← expectation_add,← expectation_add]
  constructor
  · apply Span.mono_E
    intro v
    unfold credit
    split_ifs <;> grind
  apply Span.mono_E
  intro v
  have hn := mul_nonneg (Nat.cast_nonneg (α := ℝ) l) (rate_pos k m f g v)
  unfold credit
  by_cases h : Good k f v 0
  · by_cases hw : Witness k f v b
    · simp [h,hw,hn]
    simp only [h,hw,not_false_eq_true,true_and,ite_true,ite_false,zero_add]
    split <;> linarith
  simp [h,hn]

variable (F G : ∀ j, Guess j) (hf : ∀ j i, Builds (wires j) {fun v ↦ F j v i} (B.eval j))
    (C : Polynomial ℕ) (hg : ∀ j i, Builds (wires j) {fun v ↦ G j v i} (C.eval j))
    (P R' L : Polynomial ℕ)

include hl hf hg in
theorem hard_keys_iff :
    negligible (fun j ↦ ENNReal.ofReal (Rows.score j (F j))) ↔
    negligible (fun j ↦ ENNReal.ofReal (hardKeys j (P.eval j+1) (F j) (G j)
      (R'.eval j) (L.eval j+1))) := by
  constructor
  · intro h
    exact negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal
      (hard_keys_bounds j _ _ _ _ _).1) h
  intro h
  refine negligible_of_le ?_ (negligible_ofReal_add h (negligible_ofReal_add
    (covered_secure hl B F hf R') (scaled (L+1) (exception_secure hl B F G hf C hg P))))
  intro j
  rw [Polynomial.eval_add,Polynomial.eval_one]
  exact ENNReal.ofReal_le_ofReal (hard_keys_bounds j _ _ _ _ _).2

include hl in
theorem circular_iff_hard_keys :
    Circular ↔ ∀ (b' : Polynomial ℕ) (f' : ∀ j, Guess j),
      (∀ j i, Builds (wires j) {fun v ↦ f' j v i} (b'.eval j)) →
      ∃ (c' : Polynomial ℕ) (g' : ∀ j, Guess j) (p' r' l' : Polynomial ℕ),
        (∀ j i, Builds (wires j) {fun v ↦ g' j v i} (c'.eval j)) ∧
        negligible (fun j ↦ ENNReal.ofReal (hardKeys j (p'.eval j+1) (f' j) (g' j)
          (r'.eval j) (l'.eval j+1))) := by
  rw [Rows.circular_iff_prefix hl]
  constructor
  · intro h b' f' hf'
    exact ⟨b',f',1,1,1,hf',(hard_keys_iff hl b' f' f' hf' b' hf' 1 1 1).mp (h b' f' hf')⟩
  intro h b' f' hf'
  obtain ⟨c',g',p',r',l',hg',hu⟩ := h b' f' hf'
  exact (hard_keys_iff hl b' f' g' hf' c' hg' p' r' l').mpr hu

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
