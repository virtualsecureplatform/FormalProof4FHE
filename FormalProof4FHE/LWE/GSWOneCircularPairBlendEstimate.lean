import FormalProof4FHE.LWE.GSWOneCircularPairBlendLinear

/-! # A rank estimate after averaging the tests -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PairBlend
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Mini.Remix (atRoot)
open PlantedMasks (delta)

open PairTranslation (Legal advantageAt)
open PairRank (table)

/-! ## Real tables obtained from polynomial tests -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Cap" => OppositePlant.allowance k
local notation "Obs" => HelperEntropy.Observation k
local notation "offer" => ViewObserver k
local notation "idx" => atRoot k

local notation "TT" => Bits (dimension k) → Bits (dimension k) → HelperEntropy.Observation k → ℝ
local notation "Gaps" => Bits (dimension k) → Bits (dimension k) → ℝ

def Available (m : ℕ) (G : Gaps) (T : TT) :=
  ∃ (J : Type) (_ : Fintype J), Fintype.card J ≤ 2^Cap ∧
    ∃ (z : Ks → J → Obs) (D : Ks → J → offer) (a : Ks → Ks → J),
      PairTranslation.Fits k D m ∧
      G = (fun s t ↦ PairTranslation.gap k s (z s (a s t)) (D s (a s t))) ∧
      T = fun t s ↦ PairTranslation.read k (z s (a s t)) (D s (a s t))

theorem bounded {m : ℕ} {G : Gaps} {T : TT} (h : Available k m G T) (t s : Ks) (X : Obs) :
    |T t s X| ≤ 1 := by
  obtain ⟨_,_,_,_,_,_,_,_,rfl⟩ := h
  exact PairTranslation.unit k _ _ X

noncomputable def evaluate (hk : idx ≤ k) (T : TT) (s t : Ks) :=
  PairRank.change k hk t (T t) s

def Stable (hk : idx ≤ k) (m : ℕ) (ε : ℝ) :=
  ∀ (G : Gaps) (T : TT), Available k m G T →
    size k (fun s t ↦ G s t - evaluate k hk T s t) ≤ ε

theorem stable (hl : Hard dimension) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ hk, Stable i hk (P.eval i) (ε i) := by
  obtain ⟨ε,hε,hh⟩ := PairTranslation.stable hl P
  refine ⟨ε,hε,?_⟩
  filter_upwards [hh] with i hi
  intro hk G T ha
  obtain ⟨J,_,hj,z,D,a,hD,rfl,rfl⟩ := ha
  exact hi hk J hj z D a hD

end

/-! ## Rank is charged only after taking the signed combination -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Half" => (1/2:ℝ)^k
local notation "Bound" => OppositePlant.Room k
local notation "Cap" => OppositePlant.allowance k
local notation "idx" => atRoot k

local notation "TT" => Bits (dimension k) → Bits (dimension k) → HelperEntropy.Observation k → ℝ
local notation "Gaps" => Bits (dimension k) → Bits (dimension k) → ℝ

variable {U : Type} [Fintype U]

noncomputable def mix (w : U → ℝ) (T : U → TT) (t : Ks) :=
  blend k w (fun u ↦ T u t)

theorem exact_mix (hk : idx ≤ k) (w : U → ℝ) (T : U → TT) :
    evaluate k hk (mix k w T) = total k w (fun u ↦ evaluate k hk (T u)) := by
  funext s t
  exact linear k hk t w (fun u ↦ T u t) s

theorem finite {m : ℕ} {ε : ℝ} (hk : idx ≤ k) (hr : Bound) (he : Stable k hk m ε)
    (w : U → ℝ) (G : U → Gaps) (T : U → TT) (hw : ∑ u, |w u| = 1)
    (ha : ∀ u, Available k m (G u) (T u))
    (hc : ∀ t, PairRank.cost k hk t (mix k w T t) ≤ 2^Cap) :
    size k (total k w G) ≤ ε + Half := by
  refine (triangle k _ (evaluate k hk (mix k w T))).trans (add_le_add ?_ ?_)
  · rw [exact_mix]
    exact distance k w G _ hw (fun u ↦ he _ _ (ha u))
  rw [size,Finset.expect_comm]
  refine Finset.expect_le Finset.univ_nonempty fun t _ ↦
    PairRank.mean k hk hr t (mix k w T t) ?_ (hc t)
  exact unit k w _ hw.le (fun u ↦ bounded k (ha u) t)

def Admits (hk : idx ≤ k) (m : ℕ) (g : Gaps) :=
  ∃ (U : Type) (_ : Fintype U) (w : U → ℝ) (G : U → Gaps) (T : U → TT),
    (∑ u, |w u|) = 1 ∧ (∀ u, Available k m (G u) (T u)) ∧
    (∀ t, PairRank.cost k hk t (mix k w T t) ≤ 2^Cap) ∧ total k w G = g

end

end FormalProof4FHE.LWE.GSWOneCircular.PairBlend
