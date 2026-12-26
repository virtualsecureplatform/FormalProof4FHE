import FormalProof4FHE.LWE.GSWOneCircularAffineSupportAverage

/-! # Negligible coverage at polynomial projection cost -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.AffineSupport
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)
open NativeXor (Fits val)
open NativeShort (price ratio)

/-! ## Polynomial LWE cost forces negligible coverage by an affine table -/

section

open Tangent.Clique.Direct.Flip.Original (size size_eq)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => limit (dimension k)
local notation "R" => wideRadius k
local notation "K" => Bits (dimension k)

theorem factor_le (hk : 1 ≤ k) (D : ℕ) (hd : k ≤ D) : (2:ℝ)^k ≤ ratio N 0 ^ D := by
  have hn : 3 ≤ N := by
    rw [Switch.Slice.Partial.Graph.Owners.Combined.Active.size_eq]
    have hh : 2^5 ≤ (k+1)^5 := Nat.pow_le_pow_left (by omega) _
    omega
  have ht : (2:ℝ) ≤ ratio N 0 := by
    have he : (3:ℝ) ≤ N := by exact_mod_cast hn
    unfold NativeShort.ratio
    rw [le_div_iff₀ (by positivity),Nat.cast_zero]
    linarith
  exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hd).trans
    (pow_le_pow_left₀ (by norm_num) ht _)

theorem finite (hk : 1 ≤ k) (hg : 2*M*2^digits k < 2^scale k)
    {L I : Type} [Fintype L] [Fintype I] [Nonempty L]
    (X : L → I → K) (S : L → Finset K) (D : ℕ) (hd : k ≤ D)
    (hm : ∀ l, Models (modulus k) (2^level k) R (S l))
    (J : Polynomial ℕ) (hp : (𝔼 l, price (X l) D) ≤ J.eval k) :
    (𝔼 l, rate (X l) (S l))^2 ≤ (((cap * J).eval k:ℕ):ℝ) * (1/2:ℝ)^k := by
  rw [Polynomial.eval_mul,Nat.cast_mul,div_pow,one_pow,mul_one_div,
    le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left (factor_le k hk D hd) (sq_nonneg _)).trans
    ((average X S D (separate k hk hg) hm).trans ?_)
  exact mul_le_mul (by exact_mod_cast cap_le k) hp
    (Finset.expect_nonneg fun l _ ↦ NativeShort.price_nn _ _) (Nat.cast_nonneg _)

theorem negligible_rate {L I : ℕ → Type} [∀ i, Fintype (L i)] [∀ i, Fintype (I i)]
    [∀ i, Nonempty (L i)] (X : ∀ i, L i → I i → Bits (dimension i))
    (S : ∀ i, L i → Finset (Bits (dimension i))) (D : ℕ → ℕ)
    (hd : ∀ᶠ i in atTop, i ≤ D i)
    (hm : ∀ᶠ i in atTop, ∀ l, Models (modulus i) (2^level i) (wideRadius i) (S i l))
    (J : Polynomial ℕ) (hp : ∀ᶠ i in atTop, (𝔼 l, price (X i l) (D i)) ≤ J.eval i) :
    negligible (fun i ↦ ENNReal.ofReal (𝔼 l, rate (X i l) (S i l))) := by
  refine SearchFiber.decay_of_square _ (fun _ ↦ Finset.expect_nonneg fun _ _ ↦ rate_nn _ _) ?_
  refine negligible_of_eventuallyLE ?_ (scaled (cap*J) DiscreteGaussianTail.half_pow_negligible)
  filter_upwards [eventually_ge_atTop 1,growth,hd,hm,hp] with i hi hg hh hu hj
  exact ENNReal.ofReal_le_ofReal (finite i hi hg (X i) (S i) (D i) hh hu J hj)

theorem dimension_le : k ≤ PrecisionGates.twoWidths (atRoot k) := by
  have hh := StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix.square_bound k
  unfold PrecisionGates.twoWidths
  nlinarith

end

/-! ## The size of the correction in the four-coordinate construction -/

section

open Tangent.Clique.Direct.Flip.Original (size size_eq)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

variable (k : ℕ)
local notation "N" => dimension k
local notation "K" => Bits (dimension k)

open ParityGrid (encode belongs turn place)
open PrecisionGates (twoWidths)
local notation "Q" => ZMod (modulus k)
variable {d a : ℕ} (ι : ParityGrid.Layout (dimension k) d (a+2))

def Close (l s : K) : Prop :=
  ∀ i j : Fin N, i ≠ j → ∃ e : ℤ,
    |e| ≤ wideRadius k ∧ (2:Q)^level k * (2*turn k ι l s i j) = e

noncomputable def smallSet (l : K) : Finset K :=
  Finset.univ.filter (fun s ↦ belongs ι l s ∧ Close k ι l s)

theorem models (hl : 1 ≤ level k) (l : K) :
    Models (modulus k) (2^level k) (wideRadius k) (smallSet k ι l) := by
  intro i j
  by_cases h : i = j
  · subst j
    refine ⟨fun s ↦ (2:Q)^level k * val (s i),fun _ ↦ 0,
      (NativeXor.bit i).mul _,?_⟩
    intro s _
    cases hs : s i <;> simp [val,hs]
  have hx : ∀ s : K, ∃ e : ℤ, s ∈ smallSet k ι l →
      |e| ≤ wideRadius k ∧ (2:Q)^level k * (2*turn k ι l s i j) = e := by
    intro s
    by_cases hs : s ∈ smallSet k ι l
    · obtain ⟨e,he⟩ := (Finset.mem_filter.mp hs).2.2 i j h
      exact ⟨e,fun _ ↦ he⟩
    exact ⟨0,fun hh ↦ (hs hh).elim⟩
  choose e he using hx
  let f := fun s : K ↦ (2:Q)^level k * (val (s i)*val (s j) - 2*turn k ι l s i j)
  refine ⟨f,e,?_,?_⟩
  · have hf : Fits (belongs ι l) f := by
      refine (((ParityGrid.symmetric (R := ZMod (modulus k)) ι l).choose_spec.2 i j).mul
        (2^(level k-1))).congr ?_
      intro s _
      rw [← mul_assoc,← pow_succ,Nat.sub_add_cancel hl]
      rfl
    obtain ⟨b,c,hbc⟩ := hf
    exact ⟨b,c,fun s hs ↦ hbc s (Finset.mem_filter.mp hs).2.1⟩
  intro s hs
  refine ⟨(he s hs).1,?_⟩
  rw [Nat.cast_pow,Nat.cast_ofNat,← (he s hs).2]
  unfold f
  ring

theorem close_negligible (e : ∀ i, ParityGrid.Place i 2) :
    negligible (fun i ↦ ENNReal.ofReal (𝔼 l, 𝔼 x,
      if Close i (e i) l (encode (e i) l x) then (1:ℝ) else 0)) := by
  obtain ⟨c,hc⟩ := exists_nat_ge (Real.exp 2)
  have h := negligible_rate (fun i ↦ encode (e i)) (fun i ↦ smallSet i (e i))
    (fun i ↦ twoWidths (atRoot i)) (Eventually.of_forall dimension_le)
  have hx (i : ℕ) (l : Bits (dimension i)) (x : Bits (ParityGrid.free i (2+2))) :
      belongs (e i) l (encode (e i) l x) := ⟨x,rfl⟩
  simp only [rate,smallSet,Finset.mem_filter,Finset.mem_univ,true_and,hx] at h
  apply h _ (Polynomial.C c)
  · filter_upwards [ParityGrid.twoWidths_room] with i hi
    rw [Polynomial.eval_C]
    exact Finset.expect_le Finset.univ_nonempty fun l _ ↦
      (ParityGrid.cost (ParityGrid.covered i (by decide)) (by decide) hi (e i) l).trans hc
  filter_upwards [growth,eventually_ge_atTop 2] with i hi hk
  apply models
  have hc : 1 ≤ cutoff i := by unfold cutoff scale; rw [Nat.le_sub_iff_add_le] <;> nlinarith
  exact hc.trans (level_range i (within i hi)).1

end

end FormalProof4FHE.LWE.GSWOneCircular.AffineSupport
