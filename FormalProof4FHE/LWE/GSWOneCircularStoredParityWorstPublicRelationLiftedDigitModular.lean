import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitAnswers

/-! # Without a computational assumption, even unbounded ring expressions fail -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic (Has)
open PublicRelation.ErrorBits (parity parity_val)
open Correction.Affine (Secret Body)
open Correction.Affine.Digits (active shift payoff rate endpoint)
open Sum (inl inr)
variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "W" => width k
local notation "freshKey" => fixedRealView (p := pub) (native k) (fresh k)

def modular : Subring (Instance k → R) where
  carrier := {f | ∀ T U : Instance k, (∀ j i, parity k (T j i) = parity k (U j i)) →
    parity k (f T) = parity k (f U)}
  add_mem' := by
    intro f g hf hg T U e
    simp only [Pi.add_apply,map_add,hf T U e,hg T U e]
  zero_mem' := fun _ _ _ ↦ rfl
  neg_mem' := by
    intro f hf T U e
    simp only [Pi.neg_apply,map_neg,hf T U e]
  mul_mem' := by
    intro f g hf hg T U e
    simp only [Pi.mul_apply,map_mul,hf T U e,hg T U e]
  one_mem' := fun _ _ _ ↦ rfl

theorem modular_constant (c : R) : (fun _ ↦ c) ∈ modular k := fun _ _ _ ↦ rfl

theorem modular_entry (j : Fin M) (i : Coord k) :
    (fun T : Instance k ↦ T j i) ∈ modular k := fun _ _ h ↦ h j i

theorem variation (hk : 3 ≤ k) (X : Batch k) (y : Body k) (j : Fin M) (i : Coord k) :
    parity k (table k (vary k X y) j i) = parity k (table k X j i) := by
  have hp : 0 < cutoff k := by unfold cutoff scale; apply Nat.sub_pos_of_lt; nlinarith
  have hz : parity k ((2:R)^cutoff k) = 0 := by
    rw [map_pow,map_ofNat,show (2:ZMod 2) = 0 from by decide,zero_pow hp.ne']
  rcases i with _|i|i
  · simp [table,Matrix.fromCols,vary,Pi.smul_apply,smul_eq_mul,hz]
  · simp [table,Matrix.fromCols,vary]
  simp [table,Matrix.fromCols,vary]

def Modular (G : Algorithm k) :=
  ∀ i : Fin N, (fun T ↦ G T (inr (inl i))) ∈ modular k

theorem low_of_modular (hk : 3 ≤ k) (G : Algorithm k) (h : Modular k G) :
    LowOnly k (result k G) := by
  intro X y
  funext i
  have he : parity k (G (table k (vary k X y)) (inr (inl i))) =
      parity k (G (table k X) (inr (inl i))) := h i _ _ (variation k hk X y)
  change result k G (vary k X y) i = _
  simp only [result,bitsOf,he]

theorem modular_small (G : ∀ j, Algorithm j) (h : ∀ j, Modular j (G j)) :
    negligible (fun j ↦ ENNReal.ofReal (success j (G j))) := by
  refine negligible_of_eventuallyLE ?_ (few_negligible G)
  filter_upwards [Filter.eventually_ge_atTop 3] with j hj
  apply ENNReal.ofReal_le_ofReal
  rw [original,original]
  apply Span.mono_E
  intro s
  apply Span.mono_E
  intro X
  have hc : answers j (G j) X ⊆ {result j (G j) X} := by
    intro t ht
    obtain ⟨_,y,_,rfl⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_singleton.mpr (low_of_modular j hj _ (h j) X y)
  have hl : (answers j (G j) X).card ≤ 2^(dimension j-j) :=
    (Finset.card_le_card hc).trans (by rw [Finset.card_singleton]; exact one_le_pow₀ (by decide))
  unfold good restrict
  rw [extract_table,ite_eq_left hl]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse
