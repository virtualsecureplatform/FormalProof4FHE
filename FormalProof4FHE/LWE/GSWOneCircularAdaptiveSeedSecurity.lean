import FormalProof4FHE.LWE.GSWOneCircularAdaptiveSeedProject

/-! # Choosing complete measurements after seeing all unaffected columns -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.AdaptiveSeed
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open NativeParity (offset)
open OuterLWE (value)
open IntervalCover (noise)
open FreeSet (aux)
open DigitSlice (Observers)
open IntervalBits (loss band)
open IntervalFifteen (price)
open PrecisionBudget (span)
open LocalInterval (Partition block expand)
open ParityGrid (Place encode free)

open LocalLevels (proxy)
open SeedBudget (Fits extra localIndex localDepth globalDepth)

open NativeAux (mix mixedMask combine combined)
open LabeledProjection (Simulates)
open IntervalCover.Circuit.Gates.Decode (unpack)
open SeedMeasurements (Covered Observes)

section

variable (k : ℕ)
local notation "offer" => ViewObserver k
local notation "Obs" => HelperEntropy.Observation k
local notation "Rows" => Finset (Fin (dimension k))

local notation "D₀" => aux k

variable {j a : ℕ} (e : LocalInterval.Partition k j) (ι : ParityGrid.Place j a)
local notation "T" => block k e
local notation "hcut" => cutoff k ≤ width k - band k

local notation "r" => FreeSet.rounds k
local notation "L" => span k

open SeedMeasurements (remaining words)
def Adaptive (H : Rows) (r' n : ℕ) (F : offer) :=
  ∀ z : Obs, Observes k H r' n (observed k (watch k H r') F z)

theorem admissible (hk : hcut) {n : ℕ} {F : offer} (hp : Adaptive k T a n F)
    (hs : Fits k j a (charge k (remaining k a * n))) : Admissible k F := by
  refine ⟨j,a,_,e,ParityGrid.place j a,hs,?_⟩
  intro z
  obtain ⟨B,hB⟩ := hp z
  exact SeedMeasurements.additive k e _ hk hB le_rfl

theorem room (hl : 9 ≤ L) (hr : 1 ≤ r) (u : ℕ) :
    charge k (remaining k u * words k) ≤ extra k := by
  have hu : (5*L+7)*D₀ ≤ 48*L^2*r^2 := by
    refine (Nat.mul_le_mul (show 5*L+7 ≤ 6*L by omega)
      (Nat.mul_le_mul_left (2*r) (FreeSet.above k hr))).trans ?_
    exact le_of_eq (by ring)
  have hb : band k ≤ (L+1)^2 :=
    Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.log_mono_right (Nat.le_succ k))) _
  have hp : 4*remaining k u ≤ 5*L^2 := by
    have := (Nat.sub_le (band k) (u+1)).trans hb
    unfold SeedMeasurements.remaining
    nlinarith
  unfold charge SeedBudget.extra SeedMeasurements.words
  nlinarith only [hu,Nat.mul_le_mul_right (r^2) hp]

end

local notation "regular" => OuterLWE.Secure FreeSet.index aux

theorem general (hl : regular) (P : Polynomial ℕ) (F : Observers) (hf : Small F P)
    (h : ∀ᶠ i in atTop, ∃ (j a n : ℕ) (e : Partition i j),
      Fits i j a (charge i (SeedMeasurements.remaining i a * n)) ∧
        Adaptive i (block i e) a n (F i)) : DigitSlice.Secure noise F := by
  refine security hl P F hf ?_
  filter_upwards [h,LocalLevels.active_bound] with i hi hk
  obtain ⟨j,a,n,e,hs,hp⟩ := hi
  exact admissible i e hk hp hs

theorem slots : ∀ᶠ i in atTop, ∀ a, charge i
    (SeedMeasurements.remaining i a * SeedMeasurements.words i) ≤ extra i := by
  filter_upwards [eventually_ge_atTop (2^9),FreeSet.ready] with i hi hr
  exact room i (Nat.le_log_of_pow_le (by decide) (hi.trans (Nat.le_succ i))) hr.2.1

theorem local_block (hl : regular) (P : Polynomial ℕ) (F : Observers) (hf : Small F P)
    (h : ∀ᶠ i in atTop, ∃ e : Partition i (localIndex i),
      Adaptive i (block i e) (localDepth i) (SeedMeasurements.words i) (F i)) :
    DigitSlice.Secure noise F := by
  refine general hl P F hf ?_
  filter_upwards [h,SeedBudget.local_fits,slots] with i hi hs ht
  obtain ⟨e,he⟩ := hi
  exact ⟨_,_,_,e,SeedBudget.mono hs (ht _),he⟩

theorem whole (hl : regular) (P : Polynomial ℕ) (F : Observers) (hf : Small F P)
    (h : ∀ᶠ i in atTop, Adaptive i Finset.univ (globalDepth i)
      (SeedMeasurements.words i) (F i)) : DigitSlice.Secure noise F := by
  refine general hl P F hf ?_
  filter_upwards [h,SeedBudget.full_fits,slots] with i hi hs ht
  obtain ⟨e⟩ := LocalLevels.exists_block (i := i) le_rfl
  have he : block i e = Finset.univ :=
    Finset.eq_univ_of_card _ (by simp [LocalInterval.block_card])
  exact ⟨_,_,_,e,SeedBudget.mono hs (ht _),by rwa [he]⟩

end FormalProof4FHE.LWE.GSWOneCircular.AdaptiveSeed
