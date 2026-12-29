import FormalProof4FHE.LWE.GSWOneCircularExteriorSeedTransfer

/-! # Adaptation to the mask rows outside the parity layout -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ExteriorSeed
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open IntervalCover (noise)
open FreeSet (aux)
open DigitSlice (Observers)
open IntervalBits (band)
open PrecisionBudget (span)
open LocalInterval (Partition block expand)
open ParityGrid (Place)
open SeedBudget (Fits localIndex localDepth globalDepth)
open LabeledProjection (Simulates)
open AdaptiveSeed (charge cost rate Prepared)

/-! ## Security with mask rows fixed before the first observation -/

section

variable (k : ℕ)
local notation "offer" => ViewObserver k
local notation "S" => StoredParity.Circuit.wires k
local notation "adv" => advantage (native k) (dimension k) (publicSamples k) (noise k)
variable {j a : ℕ} (e : LocalInterval.Partition k j) (ι : ParityGrid.Place j a)
local notation "hcut" => cutoff k ≤ width k - band k

variable {H : Finset (Fin (dimension k))}

theorem comparison (hk : 2 ≤ k) (ha : hcut) {b : ℕ} (hs : Fits k j a (charge k b))
    (h : Supports k e ι H) (F : offer) (hp : ∀ B, Prepared k e ι b (given k H B F))
    {p : ℕ} (hf : Mixture S F p)
    {ε : ℝ} (hc : ∀ D : offer, Mixture S D p → Simulates k D ε) :
    LocalLevels.gap k e ι F ≤ cost k ε := by
  unfold LocalLevels.gap
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty ?_)
  exact fun l _ ↦ (Finset.abs_expect_le _ _).trans (conditional k e ι hk ha hs h F hp hf hc l)

theorem finite (hk : 2 ≤ k) (ha : hcut) {b : ℕ} (hs : Fits k j a (charge k b))
    (h : Supports k e ι H) (F : offer) (hp : ∀ B, Prepared k e ι b (given k H B F))
    (P : Polynomial ℕ) (hf : Mixture S F (P.eval k))
    {ε : ℝ} (hc : ∀ D : offer, Mixture S D (P.eval k) → Simulates k D ε) :
    adv F ≤ rate k ε := by
  have h₀ : Fits k j a 0 := SeedBudget.mono hs (Nat.zero_le _)
  have ht := SeedBudget.priced k h₀ (P := P) (ε := ε) (fun f hu ↦ LabeledProjection.close k
    (hc _ (SecretFilter.deterministic k f hu)))
  have h₁ := LocalLevels.finite k e ι hk ht F hf
  exact (sub_le_iff_le_add.mp (le_trans (le_abs_self _) h₁)).trans
    (add_le_add le_rfl (comparison k e ι hk ha hs h F hp hf hc))

end

def Admissible (k : ℕ) (F : ViewObserver k) :=
  ∃ (j a b : ℕ) (e : Partition k j) (ι : Place j a),
    Fits k j a (charge k b) ∧ ∃ H, Supports k e ι H ∧ ∀ B, Prepared k e ι b (given k H B F)

theorem security (hl : OuterLWE.Secure FreeSet.index aux) (P : Polynomial ℕ) (F : Observers)
    (hf : Small F P) (ht : ∀ᶠ i in atTop, Admissible i (F i)) :
    DigitSlice.Secure noise F := by
  obtain ⟨ε,he,h⟩ := LabeledProjection.family hl P
  have hp := IntervalFifteen.price_small he
  have hh := negligible_ofReal_add hp hp
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add
    (negligible_ofReal_add IntervalBits.loss_small hh)
    (negligible_ofReal_add (negligible_ofReal_add he hh) he))
  filter_upwards [eventually_ge_atTop 2,LocalLevels.active_bound,ht] with i hi ha hu
  obtain ⟨j,a,b,e,ι,hs,H,hr,ht⟩ := hu
  exact ENNReal.ofReal_le_ofReal (finite i e ι hi ha hs hr _ ht P (hf i) (h i))

/-! ## Adaptation to the mask rows outside the parity layout -/

section

variable (k : ℕ)
local notation "offer" => ViewObserver k
local notation "Rows" => Finset (Fin (dimension k))

variable {j a : ℕ} (e : LocalInterval.Partition k j) (ι : ParityGrid.Place j a)
local notation "T" => block k e
local notation "hcut" => cutoff k ≤ width k - band k
local notation "L" => span k

variable {H : Finset (Fin (dimension k))}

open SeedMeasurements (remaining words)
def Adaptive (H : Rows) (u n : ℕ) (F : offer) :=
  ∀ B, AdaptiveSeed.Adaptive k T u n (given k H B F)

theorem admissible (hk : hcut) {n : ℕ} {F : offer}
    (h : Supports k e ι H) (hp : Adaptive k e H a n F)
    (hs : Fits k j a (charge k (remaining k a * n))) : Admissible k F := by
  refine ⟨j,a,_,e,ι,hs,H,h,?_⟩
  intro B z
  obtain ⟨L',hL⟩ := hp B z
  exact SeedMeasurements.additive k e ι hk hL le_rfl

end
local notation "regular" => OuterLWE.Secure FreeSet.index aux

theorem general (hl : regular) (P : Polynomial ℕ) (F : Observers) (hf : Small F P)
    (h : ∀ᶠ i in atTop, ∃ (j a n : ℕ) (e : Partition i j) (ι : Place j a)
      (H : Finset (Fin (dimension i))),
      Fits i j a (charge i (SeedMeasurements.remaining i a * n)) ∧
        Supports i e ι H ∧ Adaptive i e H a n (F i)) : DigitSlice.Secure noise F := by
  refine security hl P F hf ?_
  filter_upwards [h,LocalLevels.active_bound] with i hi hk
  obtain ⟨j,a,n,e,ι,H,hs,he,hp⟩ := hi
  exact admissible i e ι hk he hp hs

theorem local_block (hl : regular) (P : Polynomial ℕ) (F : Observers) (hf : Small F P)
    (h : ∀ᶠ i in atTop, ∃ e : Partition i (localIndex i),
      Adaptive i e (block i e) (localDepth i) (SeedMeasurements.words i) (F i)) :
    DigitSlice.Secure noise F := by
  refine general hl P F hf ?_
  filter_upwards [h,SeedBudget.local_fits,AdaptiveSeed.slots] with i hi hs ht
  obtain ⟨e,he⟩ := hi
  let ι := ParityGrid.place (localIndex i) (localDepth i)
  exact ⟨_,_,_,e,ι,_,SeedBudget.mono hs (ht _),supports i e ι,he⟩

theorem layout {k j a : ℕ} (e : Partition k j) (ι : Place j a) :
    Supports k e ι (Finset.univ.map (expand k e ι)) := by
  intro x i hi
  apply ParityGrid.outside
  rintro ⟨p,rfl⟩
  exact hi (Finset.mem_map.mpr ⟨p,Finset.mem_univ _,rfl⟩)

theorem whole (hl : regular) (P : Polynomial ℕ) (F : Observers) (hf : Small F P)
    (h : ∀ᶠ i in atTop, ∃ (e : Partition i i) (ι : Place i (globalDepth i)),
      Adaptive i e (Finset.univ.map (expand i e ι)) (globalDepth i)
        (SeedMeasurements.words i) (F i)) : DigitSlice.Secure noise F := by
  refine general hl P F hf ?_
  filter_upwards [h,SeedBudget.full_fits,AdaptiveSeed.slots] with i hi hs ht
  obtain ⟨e,ι,he⟩ := hi
  exact ⟨_,_,_,e,ι,_,SeedBudget.mono hs (ht _),layout e ι,he⟩

end FormalProof4FHE.LWE.GSWOneCircular.ExteriorSeed
