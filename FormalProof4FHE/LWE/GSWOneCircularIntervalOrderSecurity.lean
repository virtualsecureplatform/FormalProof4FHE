import FormalProof4FHE.LWE.GSWOneCircularIntervalOrderCost

/-! # Ordered comparisons on the high products inside many sets -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.IntervalOrder
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction hiding mass
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open IntervalCover (noise)
open DigitSlice (Observers)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open FreeSet (aux)

open IntervalBits (out)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open ResponseOrder (Charged Route ByRank Compress Interactive toll)

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "offer" => ViewObserver k
local notation "Rows" => Finset (Fin (dimension k))
local notation "m" => FreeSet.amount k
local notation "K" => (k+1)
local notation "w" => width (FreeSet.index k)
local notation "top" => (fun _ : Fin (count k) ↦ width k)
local notation "rule" => (Fin (count k) → ℕ) → Fin (count k) → ℕ → Prop

def Available (B : rule) :=
  ∃ T : Finset Rows, Large k T ∧ ∀ A ∈ T, Route k B top (keep k A)

theorem enough {B : rule} {T : Finset Rows} (hk : FreeSet.Ready k) (ht : K^m ≤ T.card)
    (hf : ∀ A ∈ T, A.card = m ∧ Route k B top (keep k A)) : Available k B :=
  ⟨T,large k ht (fun _ ha ↦ (hf _ ha).1) hk,fun _ ha ↦ (hf _ ha).2⟩

theorem allowance {D : offer} (hf : Available k (Charged k (out k D) w)) :
    Admissible k D (bill k N) := by
  obtain ⟨T,ht,hu⟩ := hf
  refine many k ht fun A ha ↦ ⟨_,invariant k (out k D) A,?_⟩
  refine DigitErase.mono k (route k (hu _ ha)) ?_
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact Nat.cast_le.mpr (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
    (by simpa only [Fintype.card_fin] using Finset.card_le_univ A) _))

theorem via_rank {D : offer} (hf : Available k (ByRank k (out k D) w)) :
    Available k (Charged k (out k D) w) := by
  obtain ⟨T,ht,hu⟩ := hf
  exact ⟨T,ht,fun _ ha ↦ ResponseOrder.ranked k (hu _ ha)⟩

theorem via_code {D : offer} (hf : Available k (Compress k (out k D) w)) :
    Available k (Charged k (out k D) w) := by
  obtain ⟨T,ht,hu⟩ := hf
  exact ⟨T,ht,fun _ ha ↦ ResponseOrder.by_code k (hu _ ha)⟩

theorem via_protocol {D : offer} (hf : Available k (Interactive k (out k D) w)) :
    Available k (Charged k (out k D) w) := by
  obtain ⟨T,ht,hu⟩ := hf
  exact ⟨T,ht,fun _ ha ↦ ResponseOrder.by_protocol k (hu _ ha)⟩

end
local notation "regular" => OuterLWE.Secure FreeSet.index aux

theorem small_bill : negligible (fun i ↦ ENNReal.ofReal (bill i (dimension i))) := by
  refine negligible_of_le ?_ (scaled (4*(Polynomial.X+1)^14) FreeSet.decay)
  intro i
  apply ENNReal.ofReal_le_ofReal
  unfold bill
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  rw [Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_pow,Polynomial.eval_add,
    Polynomial.eval_X,Polynomial.eval_one,Switch.Slice.Partial.Graph.Owners.Combined.Active.size_eq]
  have hh : width (FreeSet.index i) ≤ (i+1)^2 :=
    Nat.pow_le_pow_left (Nat.succ_le_succ (FreeSet.below_outer i)) 2
  refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hh 2)).trans ?_
  exact le_of_eq (by ring)

theorem uniform (hl : regular) (P : Polynomial ℕ) (δ : ℕ → ℝ)
    (hd : negligible (fun i ↦ ENNReal.ofReal (δ i))) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ k in atTop, ∀ D : ViewObserver k,
        Mixture (StoredParity.Circuit.wires k) D (P.eval k) → Admissible k D (δ k) →
          advantage (native k) (dimension k) (publicSamples k) (noise k) D ≤ ε k := by
  obtain ⟨ε,he,hc⟩ := OuterLWE.family hl P
  have hp := IntervalFifteen.price_small he
  refine ⟨_,negligible_ofReal_add (negligible_ofReal_add
    (negligible_ofReal_add (negligible_ofReal_add hd hd) ActiveProducts.loss_small) hp) hp,?_⟩
  filter_upwards [FreeSet.ready] with k hk
  exact fun D hf ha ↦ bound k hk hf (hc k) ha

theorem security (hl : regular) (P : Polynomial ℕ) (D : Observers) (hd : Small D P)
    (hf : ∀ᶠ k in atTop, Available k (Charged k (out k (D k)) (toll k))) :
    DigitSlice.Secure noise D := by
  obtain ⟨δ,he,hc⟩ := uniform hl P _ small_bill
  refine negligible_of_eventuallyLE ?_ he
  filter_upwards [hc,hf] with k hk hu
  exact ENNReal.ofReal_le_ofReal (hk _ (hd k) (allowance k hu))

theorem rank (hl : regular) (P : Polynomial ℕ) (D : Observers) (hd : Small D P)
    (hf : ∀ᶠ k in atTop, Available k (ByRank k (out k (D k)) (toll k))) :
    DigitSlice.Secure noise D :=
  security hl P D hd (hf.mono fun k hk ↦ via_rank k hk)

theorem code (hl : regular) (P : Polynomial ℕ) (D : Observers) (hd : Small D P)
    (hf : ∀ᶠ k in atTop, Available k (Compress k (out k (D k)) (toll k))) :
    DigitSlice.Secure noise D :=
  security hl P D hd (hf.mono fun k hk ↦ via_code k hk)

theorem protocol (hl : regular) (P : Polynomial ℕ) (D : Observers) (hd : Small D P)
    (hf : ∀ᶠ k in atTop, Available k (Interactive k (out k (D k)) (toll k))) :
    DigitSlice.Secure noise D :=
  security hl P D hd (hf.mono fun k hk ↦ via_protocol k hk)

end FormalProof4FHE.LWE.GSWOneCircular.IntervalOrder
