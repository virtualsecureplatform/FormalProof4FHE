import FormalProof4FHE.LWE.GSWOneCircularExteriorSeedMasks

/-! # Projecting a secret with exterior bits cleared -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ExteriorSeed
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open NativeParity (offset)
open IntervalCover (noise)
open FreeSet (aux)
open IntervalBits (band)
open IntervalFifteen (price)
open LocalInterval (block expand)
open ParityGrid (encode free)
open SeedBudget (Fits)
open NativeAux (mix)
open LabeledProjection (Simulates)
open AdaptiveSeed (watch observed charge partialScore cost Prepared)

/-! ## Using independent labels for the shift and the projected secret -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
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
local notation "hcut" => cutoff k ≤ width k - band k
local notation "image" => BinaryAux.Image k (aux k)
local notation "which" => watch k (block k e) a

open AdaptiveSeed (change restored seen add_phase)

theorem projected {b : ℕ} (hs : Fits k j a (charge k b))
    (F : offer) (hp : Prepared k e ι b F) {p : ℕ} (hf : Mixture S F p)
    {ε : ℝ} (hc : ∀ D : offer, Mixture S D p → Simulates k D ε)
    (l t : Ks) (z : Obs) :
    (𝔼 x, |partialScore k which F (key t x) z
        (offset (key t x) z + rel l (key l x)) -
      partialScore k which F (key t x) z (offset (key t x) z)|) ≤
        price k ε + price k ε := by
  simp only [partialScore,← SquaredBias.expectation_sub]
  apply LocalReserve.convex
  intro X hX
  obtain ⟨C,G,hG⟩ := OuterLWE.factors k µ J D₀ X hX
  simp only [hG]
  obtain ⟨f,v,ht⟩ := seen k e ι hp l (fun u ↦ G u + z)
  let tag (x : seed) :=
    (BinaryAux.code C (key t x),f (BinaryAux.code C (key t x)) x)
  let D (u : image × Bits b) := observed k which F (G u.1 + z)
  have he := SeedBudget.local_energy k e ι t tag (AdaptiveSeed.label_budget k b) hs
  have hb := LabeledProjection.difference k _ _ he D
    (fun i ↦ hc _ (AdaptiveSeed.size k which F hf (G i.1 + z)))
    (fun u ↦ z + (0,v u.1 u.2)) (fun _ ↦ z)
  refine le_trans (le_of_eq ?_) hb
  refine Finset.expect_congr rfl fun x _ ↦ ?_
  rw [add_phase,AdaptiveSeed.phase]
  exact congrArg (fun c ↦ |c - adj (D (tag x)) (key t x) (offset (key t x) z)|)
    (SeedMeasurements.same k _ _ _ _ _ (ht _ x))

theorem transport (ha : hcut) {b : ℕ} (hs : Fits k j a (charge k b))
    (F : offer) (hp : Prepared k e ι b F) {p : ℕ} (hf : Mixture S F p)
    {ε : ℝ} (hc : ∀ D : offer, Mixture S D p → Simulates k D ε)
    (l t : Ks) (z : Obs) :
    (𝔼 x, |adj F (key t x) (offset (key t x) z + rel l (key l x)) -
      adj F (key t x) (offset (key t x) z)|) ≤ cost k ε := by
  refine le_trans ?_ (add_le_add (add_le_add le_rfl (projected k e ι hs F hp hf hc l t z)) le_rfl)
  rw [← Finset.expect_const (ι := seed) Finset.univ_nonempty ε,← Finset.expect_add_distrib,
    ← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun x _ ↦ ?_
  let s := key t x
  let v := offset s z
  have h₁ := change k which F hf hc s z (v + rel l (key l x))
  have h₂ := change k which F hf hc s z v
  rw [restored k e ι ha l (key l x)] at h₁
  have he : mix k which v v = v := by funext i; simp [NativeAux.mix]
  rw [he] at h₂
  refine (abs_sub_le _ (partialScore k which F s z v) _).trans (add_le_add ?_
    ((abs_sub_comm _ _).le.trans h₂))
  exact (abs_sub_le _ _ _).trans (add_le_add h₁ le_rfl)

end

/-! ## Retaining only a support of the varying secret in the masks -/

section

variable (k : ℕ)
local notation "I" => Fin (dimension k)
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "Obs" => HelperEntropy.Observation k
local notation "Rows" => Finset (Fin (dimension k))
local notation "S" => StoredParity.Circuit.wires k
local notation "Mask" => PlantedMasks.Mask k
variable {j a : ℕ} (e : LocalInterval.Partition k j) (ι : ParityGrid.Place j a)
local notation "T" => block k e
local notation "E" => expand k e ι
local notation "seed" => Bits (free j (a+2))
local notation "key" => encode (expand k e ι)
local notation "hcut" => cutoff k ≤ width k - band k
local notation "base" => LocalLevels.proxy k e ι

variable {H : Finset (Fin (dimension k))}
local notation "short" l:arg => encode (expand k e ι) (restrict k H l)
local notation "ext" => contribution k H

def Supports (H : Rows) := ∀ (x : seed) (i : I), i ∉ H → ParityGrid.code E x i = false

theorem supports : Supports k e ι T := LocalInterval.untouched k e ι

theorem trim (h : Supports k e ι H) (l : Ks) (x : seed) :
    restrict k H (key l x) = (short l) x := by
  funext i
  by_cases hi : i ∈ H
  · simp [restrict,encode,Parity.combine,hi]
  simp [restrict,encode,Parity.combine,hi,h x i hi]

theorem fixed (h : Supports k e ι H) (l : Ks) (x : seed) (B : Mask) :
    ext (key l x) B = ext l B := by
  have he : restrict k Hᶜ (key l x) = restrict k Hᶜ l := by
    funext i
    by_cases hi : i ∈ H
    · simp [restrict,hi]
    simp [restrict,encode,Parity.combine,hi,h x i hi]
  rw [contribution,he]
  rfl

theorem affine (hk : 2 ≤ k) (h : Supports k e ι H) (l : Ks) (B : Mask) :
    ∃ z : Obs, ∀ x : seed,
      ext (key l x) B + base l (key l x) = offset ((short l) x) z := by
  obtain ⟨A,v,hv⟩ := LocalLevels.affine k e ι hk l
  have ha : insert k H A A = A := by ext i c; simp [insert]
  refine ⟨(-A,ext l B + ext l A + v),fun x ↦ ?_⟩
  have he := split k H (key l x) A A
  rw [ha,trim k e ι h,fixed k e ι h] at he
  rw [hv _ ⟨x,rfl⟩,he,fixed k e ι h]
  simp only [offset,vecMul_neg]
  abel

theorem conditional (hk : 2 ≤ k) (ha : hcut) {b : ℕ} (hs : Fits k j a (charge k b))
    (h : Supports k e ι H) (F : offer) (hp : ∀ B, Prepared k e ι b (given k H B F))
    {p : ℕ} (hf : Mixture S F p)
    {ε : ℝ} (hc : ∀ D : offer, Mixture S D p → Simulates k D ε) (l : Ks) :
    (𝔼 x, |LocalLevels.change k e ι F l (key l x)|) ≤ cost k ε := by
  simp only [LocalLevels.change,condition k H F,← Finset.expect_sub_distrib]
  refine (Finset.expect_le_expect fun x _ ↦ Finset.abs_expect_le _ _).trans ?_
  rw [Finset.expect_comm]
  refine Finset.expect_le Finset.univ_nonempty fun B _ ↦ ?_
  obtain ⟨z,hz⟩ := affine k e ι hk h l B
  simp only [← add_assoc,trim k e ι h,hz]
  exact transport k e ι ha hs _ (hp B) (size k H B hf) hc l (restrict k H l) z

end

end FormalProof4FHE.LWE.GSWOneCircular.ExteriorSeed
