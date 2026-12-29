import FormalProof4FHE.LWE.GSWOneCircularAdaptiveSeedSplice

/-! # Adaptive choices on the remaining interval columns -/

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

/-! ## Choosing the second observation after fixing the projection -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "Y" => Affine.Body k
local notation "Obs" => HelperEntropy.Observation k
local notation "µ" => noise k

local notation "J" => FreeSet.index k

local notation "S" => StoredParity.Circuit.wires k
local notation "D₀" => aux k

local notation "adj" => IntervalDepth.observe k (noise k)
variable {j a : ℕ} (e : LocalInterval.Partition k j) (ι : ParityGrid.Place j a)
local notation "seed" => Bits (free j (a+2))
local notation "key" => encode (expand k e ι)
local notation "rel" => LocalLevels.delta k e ι

local notation "image" => BinaryAux.Image k (aux k)

local notation "which" => watch k (block k e) a

theorem add_phase (F : offer) (s : Ks) (z : Obs) (v : Y) :
    value k µ F s (z+(0,v)) = adj F s (offset s z + v) := by
  rw [phase,SecretFilter.offset_add]
  simp [offset]

theorem fixed {b : ℕ} (hs : Fits k j a (charge k b))
    (F : offer) (hp : Prepared k e ι b F) {p : ℕ} (hf : Mixture S F p)
    {ε : ℝ} (hc : ∀ D : offer, Mixture S D p → Simulates k D ε)
    (l : Ks) (C : Fin D₀ → Ks) (G : image → Obs) (z : Obs) :
    (𝔼 x, |adj (observed k which F (G (BinaryAux.code C (key l x)))) (key l x)
        (offset (key l x) z + rel l (key l x)) -
      adj (observed k which F (G (BinaryAux.code C (key l x)))) (key l x)
        (offset (key l x) z)|) ≤ price k ε + price k ε := by
  obtain ⟨t,v,ht⟩ := seen k e ι hp l G
  let tag (x : seed) :=
    (BinaryAux.code C (key l x),t (BinaryAux.code C (key l x)) x)
  let D (u : image × Bits b) := observed k which F (G u.1)
  have he := SeedBudget.local_energy k e ι l tag (label_budget k b) hs
  have hb := LabeledProjection.difference k _ _ he D
    (fun i ↦ hc _ (size k which F hf (G i.1)))
    (fun u ↦ z + (0,v u.1 u.2)) (fun _ ↦ z)
  refine le_trans (le_of_eq ?_) hb
  refine Finset.expect_congr rfl fun x _ ↦ ?_
  rw [add_phase,phase]
  exact congrArg (fun c ↦ |c - adj (D (tag x)) (key l x) (offset (key l x) z)|)
    (SeedMeasurements.same k _ _ _ _ _ (ht _ x))

theorem projected {b : ℕ} (hs : Fits k j a (charge k b))
    (F : offer) (hp : Prepared k e ι b F) {p : ℕ} (hf : Mixture S F p)
    {ε : ℝ} (hc : ∀ D : offer, Mixture S D p → Simulates k D ε)
    (l : Ks) (z : Obs) :
    (𝔼 x, |partialScore k which F (key l x) z
        (offset (key l x) z + rel l (key l x)) -
      partialScore k which F (key l x) z (offset (key l x) z)|) ≤
        price k ε + price k ε := by
  simp only [partialScore,← SquaredBias.expectation_sub]
  apply LocalReserve.convex
  intro X hX
  obtain ⟨C,G,hG⟩ := OuterLWE.factors k µ J D₀ X hX
  simp only [hG]
  exact fixed k e ι hs F hp hf hc l C (fun t ↦ G t + z) z

end

/-! ## Comparison after adaptive choice of measurements -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "Obs" => HelperEntropy.Observation k

local notation "S" => StoredParity.Circuit.wires k

local notation "adv" => advantage (native k) (dimension k) (publicSamples k) (noise k)
variable {j a : ℕ} (e : LocalInterval.Partition k j) (ι : ParityGrid.Place j a)
local notation "seed" => Bits (free j (a+2))
local notation "key" => encode (expand k e ι)
local notation "rel" => LocalLevels.delta k e ι
local notation "hcut" => cutoff k ≤ width k - band k

local notation "which" => watch k (block k e) a
local notation "base" => LocalLevels.proxy k e ι

noncomputable def cost (ε : ℝ) := ε + (price k ε + price k ε) + ε

theorem common_offset (hk : 2 ≤ k) (l : Ks) :
    ∃ z : Obs, ∀ x : seed, base l (key l x) = offset (key l x) z := by
  obtain ⟨A,v,h⟩ := LocalLevels.affine k e ι hk l
  refine ⟨(-A,v),fun x ↦ ?_⟩
  rw [h _ ⟨x,rfl⟩]
  simp [offset,vecMul_neg,add_comm]

theorem conditional (hk : 2 ≤ k) (ha : hcut) {b : ℕ} (hs : Fits k j a (charge k b))
    (F : offer) (hp : Prepared k e ι b F) {p : ℕ} (hf : Mixture S F p)
    {ε : ℝ} (hc : ∀ D : offer, Mixture S D p → Simulates k D ε) (l : Ks) :
    (𝔼 x, |LocalLevels.change k e ι F l (key l x)|) ≤ cost k ε := by
  obtain ⟨z,hz⟩ := common_offset k e ι hk l
  refine le_trans ?_ (add_le_add (add_le_add le_rfl (projected k e ι hs F hp hf hc l z)) le_rfl)
  rw [← Finset.expect_const (ι := seed) Finset.univ_nonempty ε,← Finset.expect_add_distrib,
    ← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun x _ ↦ ?_
  let s := key l x
  let v := offset s z
  have h₁ := change k which F hf hc s z (v + rel l s)
  have h₂ := change k which F hf hc s z v
  rw [restored k e ι ha l s] at h₁
  have he : mix k which v v = v := by funext i; simp [NativeAux.mix]
  rw [he] at h₂
  rw [LocalLevels.change,hz]
  refine (abs_sub_le _ (partialScore k which F s z v) _).trans (add_le_add ?_
    ((abs_sub_comm _ _).le.trans h₂))
  exact (abs_sub_le _ _ _).trans (add_le_add h₁ le_rfl)

theorem comparison (hk : 2 ≤ k) (ha : hcut) {b : ℕ} (hs : Fits k j a (charge k b))
    (F : offer) (hp : Prepared k e ι b F) {p : ℕ} (hf : Mixture S F p)
    {ε : ℝ} (hc : ∀ D : offer, Mixture S D p → Simulates k D ε) :
    LocalLevels.gap k e ι F ≤ cost k ε := by
  unfold LocalLevels.gap
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty ?_)
  exact fun l _ ↦ (Finset.abs_expect_le _ _).trans (conditional k e ι hk ha hs F hp hf hc l)

noncomputable def rate (ε : ℝ) :=
  loss k (band k) + (price k ε + price k ε) + cost k ε

theorem finite (hk : 2 ≤ k) (ha : hcut) {b : ℕ} (hs : Fits k j a (charge k b))
    (F : offer) (hp : Prepared k e ι b F) (P : Polynomial ℕ) (hf : Mixture S F (P.eval k))
    {ε : ℝ} (hc : ∀ D : offer, Mixture S D (P.eval k) → Simulates k D ε) :
    adv F ≤ rate k ε := by
  have h₀ : Fits k j a 0 := SeedBudget.mono hs (Nat.zero_le _)
  have ht := SeedBudget.priced k h₀ (P := P) (ε := ε) (fun f hu ↦ LabeledProjection.close k
    (hc _ (SecretFilter.deterministic k f hu)))
  have h₁ := LocalLevels.finite k e ι hk ht F hf
  exact (sub_le_iff_le_add.mp (le_trans (le_abs_self _) h₁)).trans
    (add_le_add le_rfl (comparison k e ι hk ha hs F hp hf hc))

end

def Admissible (k : ℕ) (F : ViewObserver k) :=
  ∃ (j a b : ℕ) (e : Partition k j) (ι : Place j a),
    Fits k j a (charge k b) ∧ Prepared k e ι b F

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
  obtain ⟨j,a,b,e,ι,hs,ht⟩ := hu
  exact ENNReal.ofReal_le_ofReal (finite i e ι hi ha hs _ ht P (hf i) (h i))

end FormalProof4FHE.LWE.GSWOneCircular.AdaptiveSeed
