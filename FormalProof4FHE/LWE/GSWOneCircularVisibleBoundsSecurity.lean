import FormalProof4FHE.LWE.GSWOneCircularVisibleBodiesSecurity

/-! # Adaptive questions about logarithmic groups with all responses visible -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.VisibleBounds
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open Extrapolate (score)
open TFHE.NoiseBounds
open Mini.Remix (atRoot)
open PrecisionGates (twoWidths twoWidths_fits)
open FreshEntropy (reserve)
open VisibleBodies (Fits Access)
open InsideBudget (rows)

/-! ## Explicit sizes when every group can answer adaptive questions -/

section

variable (k : ℕ)

def block (i : ℕ) := Nat.log 2 i + 1

def target (i : ℕ) := 2 * rows i + scale i * block i + 2*i + 5

def initial (i : ℕ) : Finset (Fin (dimension i)) :=
  Finset.univ.map (Fin.castLEEmb (Nat.min_le_right (target i) (dimension i)))

theorem limit_eq :
    VisibleBodies.limit k (block k) (rows k) (twoWidths (atRoot k)) = target k := by
  unfold VisibleBodies.limit target rows reserve
  omega

theorem small (hk : 4096 ≤ k) : target k ≤ 226 * (k+1) * block k := by
  have ht : rows k ≤ 110 * (k+1) * block k := InsideBudget.row_cap k hk
  have hb : k+1 ≤ (k+1) * block k := Nat.le_mul_of_pos_right _ (by unfold block; omega)
  unfold target scale
  linarith only [ht,hb]

theorem fits : ∀ᶠ i in atTop, target i ≤ width i := by
  filter_upwards [IntervalBits.band_small 1,
    IntervalBits.log_grows.eventually (eventually_ge_atTop 226),
    eventually_ge_atTop 4096] with i hi hl hk
  have hb : 226 ≤ block i := by unfold block; omega
  have ha : (block i)^2 ≤ i := by simpa [IntervalBits.band,block] using hi
  rw [sq] at ha
  have hm : 226 * block i ≤ i+1 :=
    (Nat.mul_le_mul_right _ hb).trans (ha.trans (Nat.le_succ _))
  refine (small i hk).trans ?_
  rw [mul_right_comm,width,scale,sq]
  exact Nat.mul_le_mul_right _ hm

theorem initial_size : ∀ᶠ i in atTop, (initial i).card = target i := by
  filter_upwards [fits] with i hi
  have hp : width i ≤ dimension i := by
    rw [Switch.Slice.Partial.Graph.Owners.Combined.Active.size_eq]
    exact (Nat.pow_le_pow_right (by omega : 0 < i+1) (by decide : 2 ≤ 5)).trans
      (Nat.le_mul_of_pos_left _ (by decide))
  rw [initial,Finset.card_map,Finset.card_univ,Fintype.card_fin,min_eq_left (hi.trans hp)]

theorem many :
    ∀ᶠ i in atTop, Fits i (initial i).card (count i) (block i) (rows i) (twoWidths (atRoot i)) := by
  filter_upwards [initial_size,GroupReaders.available] with i hi hm
  exact ⟨hm.1,(limit_eq i).le.trans hi.ge⟩

def messages (i : ℕ) := dimension i - (5*(i+1)+1)

theorem full : ∀ᶠ i in atTop, Fits i (dimension i) (count i) 1 (messages i) 0 := by
  filter_upwards [GroupReaders.available,eventually_ge_atTop 2] with i hm hi
  refine ⟨hm.1,?_⟩
  have ht : 5*(i+1)+1 ≤ dimension i := by
    rw [Switch.Slice.Partial.Graph.Owners.Combined.Active.size_eq]
    have hh := Nat.pow_le_pow_right (by omega : 0 < i+1) (by decide : 2 ≤ 5)
    nlinarith
  rw [VisibleBodies.limit,messages,scale,mul_one,mul_zero]
  omega

end

/-! ## Fresh-key results with visible responses and logarithmic groups -/

section

local notation "Adv" k:arg d:arg =>
  advantage (native k) (dimension k) (publicSamples k) (fresh k) d

local notation "Sets" i:arg => Finset (Fin (dimension i))

local notation "runTest" i:arg D:arg => liftObserver (native i) (dimension i) (publicSamples i) D

open Operational (Reusable Through)

theorem statistical (D : ∀ i, ViewObserver i)
    (hd : ∀ᶠ i in atTop, Access i Finset.univ (fun _ ↦ true) (runTest i (D i))
      (count i) 1 (messages i)) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  apply VisibleBodies.statistical D
  filter_upwards [full,hd] with i hi hh
  refine ⟨_,_,_,_,?_,hh⟩
  simpa using hi

def Eligible (D : ∀ i, ViewObserver i) :=
  ∀ᶠ i in atTop, ∃ T : Sets i, target i ≤ T.card ∧
    Access i T (InternalCounts.active i T) (runTest i (D i)) (count i) (block i) (rows i)

/-- T can depend on the observer and the index. -/
theorem combined (hl : Hard twoWidths) :
    Reusable fresh ∧ Through fresh 14 ∧
    ∀ (P : Polynomial ℕ) (D : ∀ i, ViewObserver i), Small D P → Eligible D →
      negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  obtain ⟨hr,ht⟩ := PrecisionGates.twoWidths_family hl
  refine ⟨hr,ht,fun P D hD ha ↦ VisibleBodies.security twoWidths twoWidths_fits hl P D hD ?_⟩
  filter_upwards [many,ha] with i hi hh
  obtain ⟨T,ht,he⟩ := hh
  exact ⟨T,_,_,_,⟨hi.1,(limit_eq i).le.trans ht⟩,he⟩

theorem fixed (hl : Hard twoWidths) (P : Polynomial ℕ) (D : ∀ i, ViewObserver i) (hD : Small D P)
    (hd : ∀ᶠ i in atTop, Access i (initial i) (InternalCounts.active i (initial i))
      (runTest i (D i)) (count i) (block i) (rows i)) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  apply (combined hl).2.2 P D hD
  filter_upwards [initial_size,hd] with i hi hh
  exact ⟨initial i,hi.ge,hh⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.VisibleBounds
