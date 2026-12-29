import FormalProof4FHE.LWE.GSWOneCircularPanelVerticesCount

/-! # Adaptive records of any fixed density below one with limited variation on mask columns -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PanelVertices
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open IntervalCover (noise)
open DigitSlice (Observers)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open FreeSet (aux)
open FreeSet (amount)
open ExposedGroups (Records)
open PanelRecords (Few)
open StableVertices (Preserves)

/-! ## Every fixed fraction strictly below the full set -/

section

theorem unbounded (b : ℕ) (hb : 0 < b) :
    Tendsto (fun i ↦ bits i b) atTop atTop := by
  refine tendsto_atTop.2 fun c ↦ ?_
  filter_upwards [FreeSet.sparsity c,FreeSet.ready] with i hi hk
  have hs : 0 < amount i := by
    have := hk.2.1
    unfold amount
    positivity
  exact (Nat.le_div_iff_mul_le hs).mpr (hi.trans (Nat.le_mul_of_pos_left _ hb))

theorem length {p : ℝ} (hp : p < 1) :
    ∀ᶠ i : ℕ in atTop, p*dimension i + amount i +
      (1/2:ℝ)^(bits i 1)*dimension i ≤ dimension i := by
  let q := (1-p)/2
  obtain ⟨c,hc⟩ := exists_pow_lt_of_lt_one (show 0 < q by unfold q; linarith)
    (by norm_num : (1/2:ℝ) < 1)
  filter_upwards [(unbounded 1 (by decide)).eventually (eventually_ge_atTop c),
    StableVertices.room (show p+q < 1 by unfold q; linarith),FreeSet.ready] with i hi hr hk
  have hl : (amount i:ℝ) ≤ i+1 := by exact_mod_cast hk.2.2.trans (Nat.log_le_self _ _)
  have he := mul_le_mul_of_nonneg_right
    ((pow_le_pow_of_le_one (by norm_num) (by norm_num) hi).trans hc.le)
    (by positivity : (0:ℝ) ≤ dimension i)
  linarith

end

section
variable (k : ℕ)
local notation "N" => dimension k
local notation "m" => amount k
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "Cover" => HelperEntropy.Observation k → Finset (Fin (dimension k))
local notation "Dets" => Fin (dimension k) → ViewObserver k

def Bounded (b : ℕ) (p ρ : ℝ) (F : offer) :=
  ∃ (B : Cover) (D : Dets), Records k D B ∧ (∀ i, Mixture wire (D i) b) ∧ Few k B ∧
    Preserves k B F ∧ CleanTrials.failures k p B ≤ ρ

theorem sufficient {p : ℝ} (hp : p*N + m + (1/2:ℝ)^(bits k 1)*N ≤ N)
    {F : offer} {b : ℕ} {ρ : ℝ} (hh : Bounded k b p ρ F) :
    BySize k b 1 ρ F := by
  obtain ⟨B,D,hb,hd,hf,hs,he⟩ := hh
  refine ⟨B,D,hb,hd,hf,hs,le_trans ?_ he⟩
  refine Finset.expect_le_expect fun x _ ↦ ?_
  by_cases h : ((B x).card:ℝ) ≤ p*N
  · rw [ite_eq_left h,ite_eq_left (show ((B x).card:ℝ) + m + (1/2:ℝ)^(bits k 1)*N ≤ N
      by linarith)]
  rw [ite_eq_right h]
  split <;> norm_num

end

theorem constant (hl : OuterLWE.Secure FreeSet.index aux) (P : Polynomial ℕ)
    (F : Observers) (hf : Small F P) {ρ : ℕ → ℝ}
    (hr : negligible (fun i ↦ ENNReal.ofReal (ρ i))) {p : ℝ} (hp : p < 1)
    (h : ∀ᶠ i in atTop, Bounded i (P.eval i) p (ρ i) (F i)) :
    DigitSlice.Secure noise F := by
  refine size_bound hl P F hf hr 1 ?_
  filter_upwards [h,length hp] with i hi hh
  exact sufficient i hh hi

/-! ## Records computed from the responses with unrestricted use of all masks by the reader -/

section
variable (k : ℕ)
local notation "K" => (k+1)
local notation "m" => amount k
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "Rows" => Finset (Fin (dimension k))
local notation "Cover" => HelperEntropy.Observation k → Finset (Fin (dimension k))
local notation "Dets" => Fin (dimension k) → ViewObserver k

theorem responses {B : Cover} (h : ∀ x y, x.2 = y.2 → B x = B y) : Few k B := by
  let _ : DecidableEq Rows := fun a b ↦ Classical.propDecidable (a = b)
  intro c j X
  refine le_trans (Finset.card_le_one.mpr ?_) (Nat.one_le_pow m K (by omega))
  intro a ha b hb
  obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hb
  apply h
  rfl

def FromResponses (b : ℕ) (p ρ : ℝ) (F : offer) :=
  ∃ (B : Cover) (D : Dets), Records k D B ∧ (∀ i, Mixture wire (D i) b) ∧
    (∀ x y, x.2 = y.2 → B x = B y) ∧ Preserves k B F ∧ CleanTrials.failures k p B ≤ ρ

end

/-- A response-only record imposes no restrictions on how the decision
uses masks. The record and the decision must both be stable. -/
theorem response_record (hl : OuterLWE.Secure FreeSet.index aux) (P : Polynomial ℕ)
    (F : Observers) (hf : Small F P) {ρ : ℕ → ℝ}
    (hr : negligible (fun i ↦ ENNReal.ofReal (ρ i))) {p : ℝ} (hp : p < 1)
    (h : ∀ᶠ i in atTop, FromResponses i (P.eval i) p (ρ i) (F i)) :
    DigitSlice.Secure noise F := by
  refine constant hl P F hf hr hp ?_
  filter_upwards [h] with i hi
  obtain ⟨B,D,hb,hd,hq,hs,he⟩ := hi
  exact ⟨B,D,hb,hd,responses i hq,hs,he⟩

end FormalProof4FHE.LWE.GSWOneCircular.PanelVertices
