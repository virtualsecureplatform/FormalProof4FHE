import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftCycleBitHamming

/-! # Publicly accepted recovery and overlap with any shifted helper -/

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


variable (g : Guess k)

def Similar (v : View k) (z : Y) :=
  Good k f v 0 ∧ Exceptional k (shiftedGuess k g z v) (shiftedGuess k f 0 v)

noncomputable def agreeCredit (v : View k) (z : Y) :=
  if Similar k f g v z then (1:ℝ) else 0

noncomputable def returnMass :=
  pairMean k fun z ↦ expectation K (fun v ↦ agreeCredit k f g v z)

theorem good_display (x : X) :
    Good k f (save x.2) 0 ↔ Rows.accepts k x.2 (f (save x.2)) := by
  change Rows.accepts k (unpack (native k) (publicSamples k) (save x.2))
    (shiftedGuess k f 0 (save x.2)) ↔ _
  simp only [unpack,readView_storeTranscript,shiftedGuess,Correction.shifted,
    map_zero,Prod.mk_zero_zero,add_zero]

theorem verified_bound (x : X) (hx : x ∈ support 𝒯) (z : Y) :
    agreeCredit k f g (save x.2) z ≤
      (if Exceptional k (g (save (atShift k z x).2)) x.1 then (1:ℝ) else 0) +
        Rows.cost k x := by
  rw [read_shift k g z x,agreeCredit]
  have hn := Rows.cost_nonneg k x
  split
  next h =>
    obtain ⟨ha,hb⟩ := h
    rw [good_display] at ha
    by_cases he : f (save x.2) = x.1
    · have ht : shiftedGuess k f 0 (save x.2) = x.1 := by
        simpa only [shiftedGuess,Correction.shifted,unpack,readView_storeTranscript,
          map_zero,Prod.mk_zero_zero,add_zero] using he
      rw [ht] at hb
      rw [ite_eq_left hb]
      exact le_add_of_nonneg_right hn
    have hv : 1 ≤ Rows.cost k x := Rows.separated k _ _ _ (Rows.actual_accepts k x hx) ha (Ne.symm he)
    split <;> linarith
  split <;> linarith

theorem return_bound (hk : 3 ≤ k) :
    returnMass k f g ≤ tailMass k g (pairLaw k) + (1/2:ℝ)^k := by
  rw [returnMass,tailMass,pair_sample]
  apply le_trans _ (add_le_add le_rfl (Rows.average_cost k hk))
  unfold pairMean
  rw [← expectation_const μ (expectation 𝒯 (Rows.cost k)),← expectation_add]
  apply Span.mono_E
  intro u
  rw [← expectation_const μ (expectation 𝒯 (Rows.cost k)),← expectation_add]
  apply Span.mono_E
  intro v
  dsimp only
  rw [expectation_congr_evalDist (Public.operational k),expectation_map,← expectation_add]
  unfold expectation
  refine Finset.sum_le_sum fun x _ ↦ ?_
  by_cases hx : x ∈ support 𝒯
  · exact mul_le_mul_of_nonneg_left (verified_bound k f g x hx (v-u)) ENNReal.toReal_nonneg
  simp [probOutput_eq_zero_of_not_mem_support hx]

variable (F G : ∀ j, Guess j) (hg : ∀ j i, Builds (wires j) {fun v ↦ G j v i} (B.eval j))

include hl hg in
theorem return_secure :
    negligible (fun j ↦ ENNReal.ofReal (returnMass j (F j) (G j))) := by
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add (hamming_shift hl B G hg)
    DiscreteGaussianTail.half_pow_negligible)
  filter_upwards [Filter.eventually_ge_atTop 3] with j hj
  exact ENNReal.ofReal_le_ofReal (return_bound j _ _ hj)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
