import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftCycleBitWord

/-! # Selecting enough bits at each polynomial precision -/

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


theorem choose_length (b : ℕ) :
    ∃ s : Finset I, 2^s.card ≤ 2 * (k+1)^(b+1) ∧
      (1:ℝ) / 2^s.card ≤ (1/2:ℝ)^k + 1 / ((k:ℝ)+1)^(b+1) := by
  let a := (k+1)^(b+1)
  let d := Nat.log 2 a + 1
  have hp : 0 < a := by unfold a; positivity
  have hn : k ≤ N := by
    change k ≤ 2 * (k+1)^5 * 1
    have := Nat.le_self_pow (show 5 ≠ 0 by decide) (k+1)
    omega
  obtain ⟨s,_,hs⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset I))
    (show min k d ≤ Finset.univ.card by simpa using (min_le_left k d).trans hn)
  refine ⟨s,?_,?_⟩
  · rw [hs]
    apply (Nat.pow_le_pow_right (by decide : 0 < 2) (min_le_right k d)).trans
    rw [show d = Nat.log 2 a + 1 from rfl,pow_succ,mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 hp.ne')
  rw [hs]
  rcases le_total k d with h|h
  · rw [min_eq_left h,div_pow,one_pow]
    exact le_add_of_nonneg_right (by positivity)
  rw [min_eq_right h]
  apply le_add_of_nonneg_of_le (by positivity)
  apply one_div_le_one_div_of_le (by positivity)
  exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) a).le

variable (F : ∀ j, Guess j) (hf : ∀ j i, Builds (wires j) {fun v ↦ F j v i} (B.eval j))
    (hm : ∀ j, BitFeatures j r (F j))

include hl hf hm in
theorem precision_bound (b : ℕ) :
    ∃ g : ℕ → ℝ, (∀ j, 0 ≤ g j) ∧ negligible (fun j ↦ ENNReal.ofReal (g j)) ∧
      ∀ j, wins j (F j) ≤ g j + 1 / ((j:ℝ)+1)^(b+1) := by
  choose sets hc ht using fun j ↦ choose_length j b
  let P : Polynomial ℕ := Polynomial.C 2 * (Polynomial.X + 1)^(b+1)
  have he (j : ℕ) : 2^(sets j).card ≤ P.eval j := by simpa [P] using hc j
  have hr (j : ℕ) : r^(sets j).card + 1 ≤ (P^r+1).eval j := by
    rw [Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_pow]
    apply Nat.add_le_add_right
    refine (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := r)).le _).trans ?_
    rw [← pow_mul,mul_comm,pow_mul]
    exact Nat.pow_le_pow_left (he j) _
  let G := fun j (u : ↥(sets j) → Bool) ↦
    |sliceGap j (agree j (F j) (sets j) u) (sets j) u|
  choose w _ hw using fun j ↦ Finset.exists_max_image Finset.univ (G j) Finset.univ_nonempty
  have hu := scaled P (slice_secure hl B r F hf sets hm _ hr w)
  refine ⟨fun j ↦ (1/2:ℝ)^j + ((P.eval j : ℕ):ℝ) * G j (w j),?_,
    negligible_ofReal_add DiscreteGaussianTail.half_pow_negligible hu,?_⟩
  · intro j
    unfold G
    positivity
  intro j
  rw [add_right_comm]
  refine (word_bound j (F j) (sets j)).trans (add_le_add (ht j) ?_)
  have ht' := Finset.sum_le_sum (s := Finset.univ) fun u _ ↦
    (le_abs_self _).trans (hw j u (Finset.mem_univ _))
  refine ht'.trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  exact Nat.cast_le.mpr (by simpa using he j)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
