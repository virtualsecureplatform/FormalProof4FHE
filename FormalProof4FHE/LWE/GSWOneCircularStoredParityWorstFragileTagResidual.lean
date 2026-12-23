import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstFragileTagSecurity

/-! # Stable relations among decoder outputs on genuine keys -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Fragile
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent Tangent.Clique.Direct.Reorder.Block.Fixed
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Restriction
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public (verify verified)
open Correction.Affine.Rigidity.Public.Rows.Projection (depth)

variable (k : ℕ) (f : Guess k)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "g" => native k
local notation "PP" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "fixedKey" => fixedRealView (p := publicSamples k) (native k) (fresh k)
variable {r : ℕ → ℕ} (e : LayoutAt r k)


local notation "H" => HalfAt r k
local notation "I" => Fin (r k)
local notation "phaseAt" => Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.phase g PP
open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled point_mix signed_prod SignedCost)

/-- Each selected bit can be masked by any function of the unselected bits. -/
def maskedTag {n m : ℕ} (ι : Fin m ↪ Fin n) (mask : Bits n → Bits m)
    (s : Bits n) : Bits m := fun i ↦ s (ι i) ^^ mask s i

theorem masked_balanced {n m : ℕ} (ι : Fin m ↪ Fin n) (mask : Bits n → Bits m)
    (hm : ∀ i s, mask (Prediction.toggle (ι i) s) = mask s) :
    BalancedTag (maskedTag ι mask) := by
  intro S hs
  obtain ⟨i,hi⟩ := hs
  have h (s : Bits n) : -character S (maskedTag ι mask s) =
      character S (maskedTag ι mask (Prediction.toggle (ι i) s)) := by
    unfold character
    rw [← Finset.mul_prod_erase _ _ hi,← Finset.mul_prod_erase _ (fun j ↦
      sign (maskedTag ι mask (Prediction.toggle (ι i) s) j)) hi,← neg_mul]
    congr 1
    · simp only [maskedTag,hm]
      cases h : s (ι i) <;> cases he : mask s i <;> simp [Prediction.toggle,sign,h]
    apply Finset.prod_congr rfl
    intro j hj
    simp only [maskedTag,hm]
    simp [Prediction.toggle,(Finset.mem_erase.mp hj).1]
  have ht := Fintype.expect_equiv (Prediction.toggle (ι i))
    (fun s ↦ -character S (maskedTag ι mask s)) (fun s ↦ character S (maskedTag ι mask s)) h
  rw [Finset.expect_neg_distrib] at ht
  linarith

local notation "Idx" => Fin (prime k ^ 2)
abbrev Tags := Fin (prime k ^ 2) → Tag k
variable (τ : Tags k)

def outputTag (i : Idx) : Reader k := fun v ↦ τ i (hiddenBits k (grid k i) (f v))

def stableTag (c : ℕ) (X : Batch k) : Prop :=
  ∃ (T : Finset (Fin M)) (i : Idx) (U : Finset (Fin N)),
    covers k T i U ∧ U.card ≤ allowance k c ∧
    ∀ Y : Batch k, Y.1 = X.1 → (∀ j ∈ T, Y.2 j = X.2 j) →
      outputTag k f τ i (save X) = outputTag k f τ i (save Y)

noncomputable def remaining (c : ℕ) :=
  mass k (fun s X ↦ f (save X) = s ∧ ¬ stableTag k f τ c X)

theorem residual_bound (c : ℕ) :
    wins k f ≤ remaining k f τ c + mass k (certifiedTag k τ (outputTag k f τ) c) := by
  rw [mean_score,SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card,
    remaining,mass,mass,← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro s _
  rw [score,chance,← RandomCheck.indicator,expectation_map,← expectation_add]
  apply Span.mono_E
  intro X
  by_cases hs : f (save X) = s
  · by_cases h : stableTag k f τ c X
    · have hc : certifiedTag k τ (outputTag k f τ) c s X := by
        obtain ⟨T,i,U,ht,hu,he⟩ := h
        refine ⟨T,i,U,ht,hu,?_⟩
        rw [← hs]
        exact he
      simp [hs,hc,h]
    simp [hs,h]
    split <;> norm_num
  simp [hs]
  split <;> norm_num

theorem residual_secure (hl : Hard depth) (P : Polynomial ℕ) (c : ℕ)
    (F : ∀ j, Guess j) (T : ∀ j, Tags j)
    (ht : ∀ j i, BalancedTag (T j i))
    (hu : ∀ j i, Reads j (outputTag j (F j) (T j) i) (P.eval j))
    (hr : negligible (fun j ↦ ENNReal.ofReal (remaining j (F j) (T j) c))) :
    negligible (fun j ↦ ENNReal.ofReal (wins j (F j))) :=
  negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (residual_bound j _ _ c))
    (negligible_ofReal_add hr (certified_tag_secure P T _ ht hu hl c))


theorem remaining_le (c : ℕ) : remaining k f τ c ≤ wins k f := by
  rw [mean_score,SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card,
    remaining,mass]
  apply Finset.expect_le_expect
  intro s _
  rw [score,chance,← RandomCheck.indicator,expectation_map]
  apply Span.mono_E
  intro X
  by_cases hs : f (save X) = s <;> simp [hs]
  split <;> norm_num

theorem circular_iff_tags (hl : Hard depth) :
    Circular ↔ ∀ (B : Polynomial ℕ) (F : ∀ j, Guess j), (∀ j, Fits j (F j) (B.eval j)) →
      ∃ (P : Polynomial ℕ) (c : ℕ) (T : ∀ j, Tags j),
        (∀ j i, BalancedTag (T j i)) ∧
        (∀ j i, Reads j (outputTag j (F j) (T j) i) (P.eval j)) ∧
        negligible (fun j ↦ ENNReal.ofReal (remaining j (F j) (T j) c)) := by
  rw [circular_iff_oneWay (Tangent.Clique.Direct.MaskCell.Block.Dimension.raise_dimension depth_le hl)]
  constructor
  · intro hw B F hf
    let ι (j : ℕ) := Fin.castLEEmb (show j ≤ depth j by unfold depth scale; nlinarith)
    refine ⟨B,0,fun j _ s i ↦ s (ι j i),fun j _ ↦ select_balanced (ι j),
      fun j i l ↦ hf j (grid j i (.inl (ι j l))),?_⟩
    exact negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (remaining_le j _ _ _)) (hw B F hf)
  intro h B F hf
  obtain ⟨P,c,T,ht,hu,hr⟩ := h B F hf
  exact residual_secure hl P c F T ht hu hr

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Fragile
