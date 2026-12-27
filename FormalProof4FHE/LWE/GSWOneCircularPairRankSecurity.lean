import FormalProof4FHE.LWE.GSWOneCircularPairRankEstimate

/-! # Full fresh-key security from one prescribed row and two directions -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PairRank
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Mini.Remix (atRoot)
open PlantedMasks (delta)

open PairTranslation (diff Legal advantageAt)
open OrdinaryRank (diagonal changes changes_rank)
open PlantedMasks (total_energy)

/-! ## Security with rank bounds on translated tests -/

section

local notation "Adv" => fun (i : ℕ) (D : ViewObserver i) ↦
  advantage (native i) (dimension i) (publicSamples i) (fresh i) D

theorem disclosed (hl : Hard dimension) (P : Polynomial ℕ)
    (D : ∀ i, Bits (dimension i) → ViewObserver i)
    (hD : ∀ i s, Mixture (StoredParity.Circuit.wires i) (D i s) (P.eval i))
    (hc : ∀ᶠ i in atTop, ∀ hk, Covered i hk (D i)) :
    negligible (fun i ↦ ENNReal.ofReal (𝔼 s, |advantageAt i s (D i s)|)) := by
  obtain ⟨ε,hε,hh⟩ := PairTranslation.fresh_bound hl P
  refine negligible_of_eventuallyLE ?_
    (negligible_ofReal_add hε DiscreteGaussianTail.half_pow_negligible)
  filter_upwards [hh,hc,Mini.Remix.smaller,OppositePlant.room] with i hi hg hk hr
  obtain ⟨J,_,hj,z,a,hz,hd⟩ := hg hk
  have he := hi hk J hj z (D i) a (hD i) hz
  let Z := fun s t ↦ z s (a s t)
  exact ENNReal.ofReal_le_ofReal ((absolute i hk (D i) Z).trans
    (add_le_add he (changes_small i hk hr (D i) Z hd)))

theorem original (hl : Hard dimension) (P : Polynomial ℕ)
    (D : ∀ i, ViewObserver i) (hD : Small D P)
    (hc : ∀ᶠ i in atTop, ∀ hk, Covered i hk (fun _ ↦ D i)) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  apply PairTranslation.of_bound hl P D hD DiscreteGaussianTail.half_pow_negligible
  filter_upwards [hc,OppositePlant.room] with i hi hr
  exact fun hk ↦ admits i hk hr (D i) (hi hk)

end

/-! ## Rank of a row-wise choice of translated test -/

section

variable {X Y : Type} [Fintype X] [Fintype Y]

omit [Fintype X] in
theorem add_rank (A B : Matrix X Y ℝ) : (A+B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  refine le_trans ?_ (Submodule.finrank_add_le_finrank_add_finrank _ _)
  apply Submodule.finrank_mono
  rintro _ ⟨v,rfl⟩
  refine Submodule.mem_sup.mpr ⟨_,⟨v,rfl⟩,_,⟨v,rfl⟩,?_⟩
  exact (Matrix.add_mulVec A B v).symm

theorem select_rank (b : X → Bool) (F G : X → Y → ℝ) :
    (Matrix.of (fun x ↦ if b x then F x else G x)).rank ≤
      (Matrix.of F).rank + (Matrix.of G).rank := by
  let A := Matrix.diagonal (fun x ↦ if b x then (1:ℝ) else 0)
  let B := Matrix.diagonal (fun x ↦ if b x then (0:ℝ) else 1)
  have he : Matrix.of (fun x ↦ if b x then F x else G x) =
      A * Matrix.of F + B * Matrix.of G := by
    ext i j
    cases h : b i <;> simp [A,B,diagonal_mul,h]
  rw [he]
  exact (add_rank _ _).trans (Nat.add_le_add (Matrix.rank_mul_le_right _ _)
    (Matrix.rank_mul_le_right _ _))

end

/-! ## A prescribed pivot with two translation directions -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Cap" => OppositePlant.allowance k
local notation "offer" => ViewObserver k
local notation "idx" => atRoot k

local notation "sig" => StoredParity.signal (native k) (publicSamples k)
local notation "I" => Fin (dimension k)

noncomputable def both (D : offer) (p : I) (s : Ks) :=
  PairTranslation.read k (NativePublic.offset p true (sig s)) D

def OneRow (D : offer) (p : I) :=
  (Matrix.of (MaskTranslateRank.rowTest k D p)).rank +
    (Matrix.of (both k D p)).rank ≤ 2^Cap

theorem split (D : offer) (p : I) (s : Ks) :
    PairTranslation.read k (SimultaneousKeys.shift k s p) D =
      if s p then MaskTranslateRank.rowTest k D p s else both k D p s := by
  funext X
  rcases X with ⟨A,b⟩
  cases h : s p <;> simp [SimultaneousKeys.shift,SimultaneousKeys.delta,
    PairTranslation.read,MaskTranslateRank.rowTest,ResponseEnergy.rate,both,
    NativePublic.offset,h,Prod.mk_add_mk]

theorem one (hk : idx ≤ k) (D : offer) (p : I) (hr : OneRow k D p) :
    Covered k hk (fun _ ↦ D) := by
  apply singleton k hk _ (fun s ↦ SimultaneousKeys.shift k s p)
    (fun s ↦ SimultaneousKeys.source k s p)
  simp_rw [split]
  exact (select_rank (fun s : Ks ↦ s p)
    (MaskTranslateRank.rowTest k D p) (both k D p)).trans hr

end

section

local notation "Adv" => fun (i : ℕ) (D : ViewObserver i) ↦
  advantage (native i) (dimension i) (publicSamples i) (fresh i) D

theorem pivot (hl : Hard dimension) (P : Polynomial ℕ)
    (D : ∀ i, ViewObserver i) (hD : Small D P)
    (hc : ∀ᶠ i in atTop, ∃ p, OneRow i (D i) p) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  apply original hl P D hD
  filter_upwards [hc] with i hi
  obtain ⟨p,hp⟩ := hi
  exact fun hk ↦ one i hk (D i) p hp

end

end FormalProof4FHE.LWE.GSWOneCircular.PairRank
