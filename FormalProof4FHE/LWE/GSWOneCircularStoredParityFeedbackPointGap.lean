import FormalProof4FHE.LWE.GSWOneCircularStoredParityFeedbackPointGate

/-! # Existence of a nonzero point on ordinary batches -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Feedback.Point
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open IntervalCover.Circuit.Gates.Decode (unpack)
open GSWBinaryRandomization (Monomial monomialValue)
open scoped Classical

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "AType" => Matrix (Fin N) (Fin M) R
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "read" => unpack (native k) (publicSamples k)
local notation "Q" => StoredParity.signal (native k) (publicSamples k)

open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit (Hard Builds combine)

def Spike (g : Secret k → Secret k) : Prop :=
  ∃ s, s ≠ Eliminate.origin N ∧ ∀ a, g a = if a = s then s else Eliminate.origin N

noncomputable def hit (f : Guess k) (B : Batch k) : ℝ :=
  if Spike k (step k (orient k) (gate k f) (save B)) then 1 else 0

noncomputable def rate (f : Guess k) :=
  expectation (source k) (fun x ↦ hit k f x.2)

noncomputable def reference (f : Guess k) :=
  𝔼 A : AType, 𝔼 b : Body k, hit k f (A,b)

theorem uniform_bound (hk : 2 ≤ k) (f : Guess k) :
    reference k f ≤ (1/2:ℝ)^k := by
  apply le_trans _ (StoredParity.margin k hk)
  refine Finset.expect_le Finset.univ_nonempty fun A _ ↦ ?_
  rw [Fintype.expect_eq_sum_div_card]
  simp only [Body,Fintype.card_fun,Fintype.card_fin,ZMod.card,Nat.cast_pow]
  apply div_le_div_of_nonneg_right _ (by positivity)
  let H := fun (b : Body k) (s : Secret k) ↦
    if passes k (s,A,b) s s then (1:ℝ) else 0
  have h (b : Body k) : hit k f (A,b) ≤ ∑ s, H b s := by
    have hn (s) (_ : s ∈ Finset.univ) : 0 ≤ H b s := by unfold H; split <;> norm_num
    unfold hit
    split
    next hp =>
      obtain ⟨s,hs,he⟩ := hp
      apply le_trans _ (Finset.single_le_sum hn (Finset.mem_univ s))
      have ht := he s
      rw [ite_eq_left rfl] at ht
      have hr := response k f (s,A,b) s
      change step k (orient k) (gate k f) (save (s,A,b).2) s = s at ht
      rw [hr] at ht
      split at ht
      next hv =>
        rw [ht] at hv
        simp [H,hv]
      exact (hs ht.symm).elim
    exact Finset.sum_nonneg hn
  apply (Finset.sum_le_sum (fun b _ ↦ h b)).trans
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum fun s _ ↦ StoredParity.window (native k) (publicSamples k)
    (wideRadius k) (A + delta k (orient k) s) s).trans ?_
  simp [Secret,Bits,count]

theorem agreement (hk : 2 ≤ k) (f : Guess k) (x : Sample k)
    (hx : x ∈ support (source k)) (hs : Sound k x) (hz : x.1 ≠ Eliminate.origin N) :
    hit k f x.2 = center k (orient k) f x := by
  unfold hit center
  congr 1
  apply propext
  constructor
  · rintro ⟨s,h,he⟩
    have ha := he s
    rw [ite_eq_left rfl,pointwise k hk f x hx hs] at ha
    split at ha
    next hc => exact hc.2
    exact (h ha.symm).elim
  · intro h
    exact ⟨x.1,hz,fun a ↦ by rw [pointwise k hk f x hx hs]; simp [h]⟩

theorem close (hk : 2 ≤ k) (F : ∀ j, Guess j) :
    |rate k (F k) - wins k (F k)| ≤ (1/2:ℝ)^k + (1/2:ℝ)^k := by
  apply le_trans _ (add_le_add (sound k hk) (empty_bound k))
  rw [Feedback.fixed k (orient k) F,rate,← SquaredBias.expectation_sub,← expectation_add]
  unfold expectation
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun x _ ↦ ?_
  by_cases hx : x ∈ support (source k)
  · rw [abs_mul,abs_of_nonneg ENNReal.toReal_nonneg]
    apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
    by_cases hs : Sound k x
    · by_cases hz : x.1 = Eliminate.origin N
      · simp only [bad,emptySecret,hs,hz,↓reduceIte]
        unfold hit center
        split_ifs <;> norm_num
      dsimp only
      rw [agreement k hk _ x hx hs hz]
      simp [bad,emptySecret,hs,hz]
    simp only [bad,hs,↓reduceIte]
    unfold hit center emptySecret
    split_ifs <;> norm_num
  simp [probOutput_eq_zero_of_not_mem_support hx]

noncomputable def gap (f : Guess k) := |rate k f - reference k f|

theorem compare (hk : 2 ≤ k) (F : ∀ j, Guess j) :
    |gap k (F k) - wins k (F k)| ≤ ((1/2:ℝ)^k + (1/2:ℝ)^k) + (1/2:ℝ)^k := by
  have hr : 0 ≤ reference k (F k) := by
    unfold reference
    apply Finset.expect_nonneg
    intro A _
    apply Finset.expect_nonneg
    intro b _
    unfold hit
    split <;> norm_num
  have hw : 0 ≤ wins k (F k) := by
    rw [Feedback.fixed k (orient k) F]
    unfold expectation
    apply Finset.sum_nonneg
    intro x _
    apply mul_nonneg ENNReal.toReal_nonneg
    unfold center
    split <;> norm_num
  have hc := abs_le.mp (close k hk F)
  have hu := uniform_bound k hk (F k)
  unfold gap
  rw [abs_le]
  cases le_total (rate k (F k)) (reference k (F k)) with
  | inl h => rw [abs_of_nonpos (sub_nonpos.mpr h)]; constructor <;> linarith
  | inr h => rw [abs_of_nonneg (sub_nonneg.mpr h)]; constructor <;> linarith

def Secure : Prop :=
  ∀ (P : Polynomial ℕ) (F : ∀ j, Guess j),
    (∀ j i, Builds (wires j) {fun v ↦ F j v i} (P.eval j)) →
    negligible (fun j ↦ ENNReal.ofReal (gap j (F j)))

theorem oneWay_iff : OneWay ↔ Secure := by
  have h := DiscreteGaussianTail.half_pow_negligible
  have e := negligible_ofReal_add (negligible_ofReal_add h h) h
  constructor <;> intro hs P F hf <;>
    refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add (hs P F hf) e) <;>
    filter_upwards [Filter.eventually_ge_atTop 2] with j hj <;>
    apply ENNReal.ofReal_le_ofReal <;> linarith [abs_le.mp (compare j hj F)]

theorem circular_iff (hl : Hard dimension) : Circular ↔ Secure :=
  (circular_iff_oneWay hl).trans oneWay_iff

theorem binary_iff : BinarySearch.Secure ↔ Secure :=
  BinarySearch.oneWay_iff.symm.trans oneWay_iff

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Feedback.Point
