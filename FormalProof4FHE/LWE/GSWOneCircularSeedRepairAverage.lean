import FormalProof4FHE.LWE.GSWOneCircularSeedTransformSecurity

/-! # Fixing randomness in an efficient table repair -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.SeedRepair
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction hiding fixed
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open ActiveSet (Full)
open IntervalCover (noise radiusAt)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open StoredParity.Circuit.Correction.Worst.Padding
open FormalProof4FHE.BlockBinary

open NativeTriangle (low)
open FreeSet (aux)

open UniversalShuffle (chance)
open IntervalOrdinary (ordinary)

open UniversalShuffle (mark Frequent)
open SeedTransform (Maps Admissible Both)

/-! ## Fixing randomness in a low-bit preserving repair -/

section

open IntervalCover (noise radiusAt)
open FreeSet (aux)

variable (k : ℕ)
local notation "Tr" => IntervalTriangle.Table k

open UniversalShuffle (integrate)
variable {J : Type} [Fintype J]

noncomputable def rate (R : J → Tr → Tr) : ℝ :=
  expectation (ordinary k) fun X ↦ 𝔼 j, mark k (R j X)

theorem exchange (R : J → Tr → Tr) :
    rate k R = 𝔼 j, chance k (R j <$> ordinary k) := by
  simp only [rate,chance,expectation_map]
  simp only [Fintype.expect_eq_sum_div_card,expectation,
    ← mul_div_assoc,Finset.mul_sum,← Finset.sum_div]
  rw [Finset.sum_comm]

theorem best [Nonempty J] (R : J → Tr → Tr) :
    ∃ j, rate k R ≤ chance k (R j <$> ordinary k) := by
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ
    (fun i ↦ chance k (R i <$> ordinary k)) Finset.univ_nonempty
  rw [exchange]
  exact ⟨j, Finset.expect_le Finset.univ_nonempty hj⟩

theorem transfer {Z D : Tr → Tr} (hr : ∀ X, Both k (D X) (Z X))
    (hs : SeedTransform.Masks k Z ∧ SeedTransform.Joint k Z) :
    SeedTransform.Masks k D ∧ SeedTransform.Joint k D := by
  obtain ⟨⟨I,hI,e,u,hc,he⟩,⟨L,hL,f,q,hb,hf⟩⟩ := hs
  exact ⟨⟨I,hI,e,u,hc,fun X i j ↦ ((hr X).1 i j).trans (he X i j)⟩,
    ⟨L,hL,f,q,hb,fun X ↦ ⟨fun i j ↦ ((hr X).1 i j).trans ((hf X).1 i j),
      fun j ↦ ((hr X).2 j).trans ((hf X).2 j)⟩⟩⟩

noncomputable def hits (S : Tr → Prop) :=
  expectation (ordinary k) fun X ↦ if S X then (1:ℝ) else 0

theorem gain (S : Tr → Prop) (R : J → Tr → Tr) (c : ℕ)
    (h : ∀ X, S X → 1 ≤ (c : ℝ) * 𝔼 j, mark k (R j X)) :
    hits k S ≤ (c : ℝ) * rate k R := by
  rw [hits,rate,← expectation_const_mul]
  refine integrate _ fun X ↦ ?_
  split
  · exact h _ ‹_›
  exact mul_nonneg (Nat.cast_nonneg _) (Finset.expect_nonneg fun j _ ↦ by
    unfold mark
    split <;> norm_num)

end

/-! ## One fixed choice of advice works at each parameter -/

section

open IntervalTriangle (signals)
local notation "regular" => OuterLWE.Secure FreeSet.index aux

abbrev Events := ∀ i, IntervalTriangle.Table i → Prop
def Often (S : Events) := ∃ C : Polynomial ℕ, ∀ᶠ i in atTop,
  1 ≤ ((C.eval i : ℕ) : ℝ) * hits i (S i)

variable {J : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, Nonempty (J i)]
variable (Z : Maps) (R : ∀ i, J i → IntervalTriangle.Table i → IntervalTriangle.Table i)

def Cheap (C : Polynomial ℕ) :=
  ∀ i j, Builds (signals i) (pull (R i j) (signals i)) (C.eval i)

def Preserves := ∀ᶠ i in atTop, ∀ j X, Both i (R i j X) (Z i X)

def Repairs (S : Events) (D : Polynomial ℕ) :=
  ∀ᶠ i in atTop, ∀ X, S i X → 1 ≤ ((D.eval i : ℕ) : ℝ) * 𝔼 j, mark i (R i j X)

theorem frequent {S : Events} (ho : Often S) {D : Polynomial ℕ} (hr : Repairs R S D) :
    ∃ j : ∀ i, J i, Frequent (SeedTransform.real fun i ↦ R i (j i)) := by
  obtain ⟨C,hC⟩ := ho
  choose j hj using fun i ↦ best i (R i)
  refine ⟨j,C*D,?_⟩
  filter_upwards [hC, hr] with i hi he
  rw [Polynomial.eval_mul,Nat.cast_mul,mul_assoc]
  refine hi.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  exact (gain i _ _ _ he).trans (mul_le_mul_of_nonneg_left (hj i) (Nat.cast_nonneg _))

theorem family (hl : regular) (ha : Admissible Z) {C : Polynomial ℕ} (hb : Cheap R C)
    (hp : Preserves Z R) {S : Events} (ho : Often S)
    {D : Polynomial ℕ} (hr : Repairs R S D) :
    Operational.Reusable noise ∧ Full := by
  obtain ⟨j,hj⟩ := frequent R ho hr
  refine SeedTransform.family _ hl (C := C) (fun i ↦ hb i (j i)) ?_ hj
  filter_upwards [ha,hp] with i hs he
  exact transfer i (he (j i)) hs

end

end FormalProof4FHE.LWE.GSWOneCircular.SeedRepair
