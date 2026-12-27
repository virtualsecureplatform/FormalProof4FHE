import FormalProof4FHE.LWE.GSWOneCircularMarkedCellsCover

/-! # Adaptive changes at selected cells and a bound for any graph -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.MarkedCells

open GSWSelfKey Prediction GSWSampling Security GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageParameters RecursiveQuadraticParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot smaller)
open Extrapolate (score)
open BoundedMoment
open StoredParity.Circuit (Circular)
open TFHE.NoiseBounds GSWQuadraticPreimageGSW
open NativeBias (uniform_average iid_average)
open HelperEntropy (padding modulus_split high)
open Recycle (encode rows)
open NativeTriangle (realCost correction reader raiseBatch compiled_bound)
open PrecisionGates (twoWidths twoWidths_fits)

open NativeTriangle (down low low_apply move)
open NativeShift (shifted shifted_gates)
open BareTriangle (sample output project projected observer)

open BlockChoice (countAt cells hint)
open ChoiceTable (blocks key)
open NativeTriangle (DimFamily)
open FreshSphere (order)
open SparseClique (few)
open TableShift (deviation amplify)

/-! ## Adaptive stars of marked entries in the smaller table -/

section

variable (l k : ℕ)
local notation "R" => Pairs (DimFamily.len (blocks l) k)
local notation "X" => ChoiceTable.Input l k
local notation "s" => key l k
local notation "T" => Menu k (DimFamily.len (blocks l) k)
local notation "D₀" => ViewObserver k
local notation "b" => PairRaise.base k
local notation "clear" => deviation (blocks l) k
local notation "W" => StoredParity.Circuit.wires k

noncomputable def err (D : D₀) (x : X) (G : R) := clear D (s x) (signal b (s x) G)

theorem unit (A B : ProbComp Bool) :
    |Pr[= true | A].toReal - Pr[= true | B].toReal| ≤ 1 := by
  have ht (C : ProbComp Bool) : Pr[= true | C].toReal ≤ 1 := by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one
  rw [abs_le]
  exact ⟨neg_le_sub_iff_le_add.mpr ((ht _).trans (le_add_of_nonneg_left ENNReal.toReal_nonneg)),
    (sub_le_self _ ENNReal.toReal_nonneg).trans (ht _)⟩

theorem bound (D : D₀) (x : X) (G : R) : err l k D x G ≤ 1 := unit _ _

def Stars (g : ℕ) (ε : ℝ) : Prop :=
  ∀ (J : Type) [Fintype J] (w : X → J) (V : X → T) (D : T × J → D₀) (G : T × J → R),
    Fintype.card J ≤ 2^extra k → (∀ x, picked (s x) (V x).val) →
    (∀ t, Mixture W (D t) g) →
    (𝔼 x, err l k (D (V x,w x)) x (incident (V x).val (G (V x,w x)))) ≤ ε

theorem security (hl : 1 ≤ l) (ht : l ≤ 4) (h : Hard twoWidths) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, Stars l i (P.eval i) (ε i) := by
  obtain ⟨ε,he,hε⟩ := TableShift.block l hl ht h P
  refine ⟨ε,he,?_⟩
  filter_upwards [hε,BlockChoice.ready,smaller] with i hi hr hm
  intro J _ w V D G hc hv hD
  let Z := fun t ↦ rule (q := modulus (atRoot i)) t.1.val (incident t.1.val (G t))
  have ht := hi _ (fun x ↦ (V x,w x)) D Z (by
    rw [Fintype.card_prod]
    exact (Nat.mul_le_mul_left _ hc).trans
      (card hr.2 ((blocks l).upper i) (capacity_le _ hm))) hD
  simp only [amplify,Z] at ht
  simp only [err,← restore (q := modulus (atRoot i)) _ _ _ _ (hv _)]
  exact ht

end

/-! ## Paying only for secret choices not covered by the budget -/

section

variable (l k : ℕ)
local notation "R" => Pairs (DimFamily.len (blocks l) k)
local notation "X" => ChoiceTable.Input l k
local notation "s" => key l k
local notation "T" => Menu k (DimFamily.len (blocks l) k)
local notation "D₀" => ViewObserver k
local notation "W" => StoredParity.Circuit.wires k
local notation "V₀" => Finset (Fin (DimFamily.len (blocks l) k))

def Good (G : R) (x : X) :=
  ∃ V : V₀, V.card ≤ capacity k ∧ picked (s x) V ∧ covers (s x) V G

noncomputable def cost (G : R) := 𝔼 x : X, if Good l k G x then (0:ℝ) else 1

theorem fixed {g : ℕ} {ε : ℝ} (hs : Stars l k g ε)
    (D : D₀) (hD : Mixture W D g) (G : R) :
    (𝔼 x, err l k D x G) ≤ ε + cost l k G := by
  have hc (x : X) : ∃ V : T, picked (s x) V.val ∧ (Good l k G x → covers (s x) V.val G) := by
    by_cases h : Good l k G x
    · obtain ⟨U,hu,hp,hc⟩ := h
      exact ⟨tag U hu,hp,fun _ ↦ hc⟩
    exact ⟨tag ∅ (by simp),by simp [tag,picked],by simp [h]⟩
  choose V hp hh using hc
  have ht := hs Unit (fun _ ↦ ()) V (fun _ ↦ D) (fun _ ↦ G)
    (by rw [Fintype.card_unit]; exact Nat.one_le_two_pow) hp (fun _ ↦ hD)
  refine le_trans ?_ (add_le_add ht (le_refl (cost l k G)))
  unfold cost
  rw [← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun x _ ↦ ?_
  by_cases h : Good l k G x
  · rw [ite_eq_left h,add_zero,err,err,covered _ _ _ _ (hh x h)]
  rw [ite_eq_right h]
  exact (bound l k D x G).trans (le_add_of_nonneg_left (abs_nonneg _))

theorem many {g : ℕ} {ε : ℝ} (hs : Stars l k g ε)
    (D : D₀) (hD : Mixture W D g) (G : R) (hG : ∀ x, Good l k G x) :
    (𝔼 x, err l k D x G) ≤ ε := by
  have ht := fixed l k hs D hD G
  have hc : cost l k G = 0 := by simp [cost,hG,Finset.expect]
  rwa [hc,add_zero] at ht

end

end FormalProof4FHE.LWE.GSWOneCircular.MarkedCells
