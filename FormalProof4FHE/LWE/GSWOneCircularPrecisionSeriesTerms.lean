import FormalProof4FHE.LWE.GSWOneCircularPrecisionMassSum

/-! # Security of the fresh key for signed sums of bounded mask views -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PrecisionSeries
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open NativeHalf (applyStep)
open PrecisionMass (Parts rounds)
open PrecisionBudget (needed rotate_position)
open NativeParity (accept)

/-! ## Translations and randomized rotations preserve the budget -/

section

variable {q w n m : ℕ} [NeZero q]
local notation "Pos" => Fin m
local notation "Body" => Fin m → ZMod q
local notation "Raw" => BatchTranscript (ZMod q) n m
local notation "Test" => BatchTranscript (ZMod q) n m → ProbComp Bool

variable {b k L d : ℕ}

omit [NeZero q] in
theorem shift {j : Pos} {F : Test} (h : Parts w b d j F) (v : Body) :
    Parts w b d j (NativePublic.shift (0,v) F) := by
  obtain ⟨I,hI,g,he,hg,hu⟩ := h
  refine ⟨I,hI,fun i X ↦ g i (X+(0,v)),fun X ↦ he _,fun X ↦ hg _,?_⟩
  intro i
  obtain ⟨V,hv,hr⟩ := hu i
  refine ⟨V,hv,?_⟩
  intro X Y hy hc hb
  exact hr _ _ (by simp [hy]) (by simpa using hc) (by simpa using hb)

omit [NeZero q] in
theorem step_accept (R : ℕ) (j : Pos) (F : Test) (X : Raw) :
    accept (applyStep R j F) X =
      𝔼 u : Bool, 𝔼 v : Bool, accept F (NativeHalf.halve R j u v X) := by
  simp only [accept,applyStep,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card]

theorem step (hq : q = 2^w) (hw : 0 < w) {j : Pos} {F : Test} (h : Parts w b d j F)
    (R : ℕ) : Parts w b d j (applyStep R j F) := by
  obtain ⟨I,hI,g,he,hg,hu⟩ := h
  choose f hf using rotate_position hq hw
  let g' (i : I) (X : Raw) := 𝔼 u : Bool, 𝔼 v : Bool, g i (NativeHalf.halve R j u v X)
  refine ⟨I,hI,g',?_,?_,?_⟩
  · intro X
    simp only [step_accept,he,Finset.expect_sum_comm,g']
  · intro X
    refine (Finset.sum_le_sum fun i _ ↦ show |g' i X| ≤ 𝔼 u : Bool, 𝔼 v : Bool,
        |g i (NativeHalf.halve R j u v X)| from (Finset.abs_expect_le _ _).trans
          (Finset.expect_le_expect fun _ _ ↦ Finset.abs_expect_le _ _)).trans ?_
    rw [← Finset.expect_sum_comm]
    refine Finset.expect_le Finset.univ_nonempty fun u _ ↦ ?_
    rw [← Finset.expect_sum_comm]
    exact Finset.expect_le Finset.univ_nonempty fun _ _ ↦ hg _
  intro i
  obtain ⟨V,hv,hr⟩ := hu i
  refine ⟨V.image (fun p ↦ (f p.1,p.2)),lt_of_le_of_lt Finset.card_image_le hv,?_⟩
  intro X Y hy hc hb
  refine Finset.expect_congr rfl fun u _ ↦ Finset.expect_congr rfl fun v _ ↦ ?_
  refine hr _ _ (by simp only [NativeHalf.halve,hy]) ?_ ?_
  · intro r c h'
    simp only [NativeHalf.halve,NativeHalf.roll_ne j _ h',hc r c h']
  intro a r ha
  simp only [NativeHalf.halve,NativeHalf.roll_at,hf]
  exact hb _ _ (Finset.mem_image.mpr ⟨(a,r),ha,rfl⟩)

theorem signed (hq : q = 2^w) (hl : L < w) :
    Stable (needed (rounds k w d) L b) k
      (Parts (q := q) (n := n) (m := m) w ((L+1)*b) d) where
  translate := shift
  advance := step hq (by omega)
  compare j s F hs hf χ := PrecisionMass.half hq hl j s F hs hf χ

end

/-! ## The original fresh family with a pointwise bound -/

section

open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open NativeParity (conditional Control control_of_offset)
variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "W" => width k
local notation "mark" => stamp (native k) (publicSamples k)

local notation "q" => modulus k
local notation "R" => wideRadius k
local notation "t" => retries k

local notation "rawTest" D:arg => liftObserver (native k) (dimension k) (publicSamples k) D

open PrecisionBudget (span quota limit span_lt charge charge_small)

theorem fits (hk : 48 ≤ k) : 3*(needed (rounds k W W) (span k) (quota k) + k) ≤ N := by
  have ht : needed (rounds k W W) (span k) (quota k) ≤ NativeWord.words k := by
    have h : 2^(span k) ≤ k+1 := Nat.pow_log_le_self _ (by omega)
    have hr : rounds k W W ≤ 3*(k+1)^2 := by
      unfold rounds width scale
      nlinarith
    have hu := Nat.mul_le_mul hr (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left h 2))
    have hv : 48*(k+1)^4 ≤ (k+1)^5 := by
      rw [pow_succ _ 4,mul_comm 48]
      exact Nat.mul_le_mul_left _ (by omega)
    have hm : 3*(k+1)^2*(4*(k+1)^2)*4 ≤ (k+1)^5 := by nlinarith only [hv]
    unfold needed quota NativeWord.words
    omega
  exact le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right ht k))
    (NativeWord.enough k (by omega))

def Limited (D : Ks → offer) :=
  ∀ s, ∀ j, Control k j → Parts W (limit k) W j (rawTest (D s))

theorem finite (hk : 48 ≤ k) (D : Ks → offer) (hd : Limited k D) :
    conditional k D ≤ charge k := by
  have hq : q = 2^W := by unfold modulus; rfl
  refine many (signed (k := k) (b := quota k) (d := W) hq (span_lt k)) R t hq
    (Nat.zero_lt_of_lt (span_lt k)) (fits k hk) mark (fun s ↦ rawTest (D s)) ?_
  exact fun s _ j hj ↦ hd s j (control_of_offset k s j hj)

/-- The observer may even be selected separately at each secret. -/
theorem conditional_secure (D : ∀ i, NativeWord.Informed i)
    (hd : ∀ᶠ i in atTop, Limited i (D i)) :
    negligible (fun i ↦ ENNReal.ofReal (conditional i (D i))) := by
  refine negligible_of_eventuallyLE ?_ charge_small
  filter_upwards [hd,eventually_ge_atTop 48] with i hi hk
  exact ENNReal.ofReal_le_ofReal (finite i hk _ hi)

theorem original (D : ∀ i, ViewObserver i)
    (hd : ∀ᶠ i in atTop, Limited i (fun _ ↦ D i)) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) :=
  negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal (NativeParity.advantage_le i (D i)))
    (conditional_secure _ hd)

end

end FormalProof4FHE.LWE.GSWOneCircular.PrecisionSeries
