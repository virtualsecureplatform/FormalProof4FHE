import FormalProof4FHE.LWE.GSWOneCircularGridRankParameters

/-! # Rank and communication with three completely visible levels -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.GridRank
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Mini.Remix (atRoot)
open Extrapolate (score)
open PairBalance (test)
open RelativeMask (move localTest preserve Approx)

open NativeHints (expose observeBody translated translate_body)
open NativeCarry (shift cancel)
open ParityGrid (Layout encode code free place Place)
open PrecisionGates (twoWidths twoWidths_fits)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow)

/-! ## Interactive security in the original self-key experiment -/

section

local notation "Adv" => fun (i : ℕ) (D : ViewObserver i) ↦
  advantage (native i) (dimension i) (publicSamples i) (fresh i) D

open Tangent.Clique.Direct.Reorder.Block (cubic fits)
open Operational (Reusable Through)

def Ranked (a d k : ℕ) (D : ViewObserver k) :=
  ∀ X, (Matrix.of (localTest k (action k a) D X)).rank ≤ budget k a d

def Interactive (a d k : ℕ) (D : ViewObserver k) :=
  ∀ X, ∃ l ≤ budget k a d, Mask.Protocol l (localTest k (action k a) D X)

theorem protocol {a d k : ℕ} {D : ViewObserver k} (h : Interactive a d k D) :
    Ranked a d k D := by
  intro X
  obtain ⟨l,hl,hp⟩ := h X
  exact (NativeProtocol.protocol_rank hp).trans hl

theorem by_rank {a : ℕ} (dims : ℕ → ℕ) (hd : ∀ i, dims i ≤ dimension i)
    (hl : Hard dims) (hp : ParityGrid.Suitable a dims)
    (hc : ∀ᶠ i in atTop, overhead i (dims (atRoot i)) ≤ free i (a+2))
    (P : Polynomial ℕ) (D : ∀ i, ViewObserver i) (hD : Small D P)
    (ht : ∀ᶠ i in atTop, Ranked a (dims (atRoot i)) i (D i)) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  refine family dims hd hl hp P D hD (fun i ↦ budget i a (dims (atRoot i))) (fun _ ↦ 0)
    ?_ (hc.mono fun i hi ↦ price i a _ hi) (ht.mono fun i hi ↦ RelativeMask.exact_rank i _ _ hi)
  simp only [ENNReal.ofReal_zero]
  exact negligible_zero

theorem two_levels (hl : Hard cubic) (P : Polynomial ℕ) (D : ∀ i, ViewObserver i)
    (hD : Small D P) (ht : ∀ᶠ i in atTop, Ranked 1 (cubic (atRoot i)) i (D i)) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) :=
  by_rank cubic fits hl ParityGrid.cubic_room (by simpa only [one_mul] using rate_two 1)
    P D hD ht

theorem three_levels (hl : Hard twoWidths) (P : Polynomial ℕ) (D : ∀ i, ViewObserver i)
    (hD : Small D P) (ht : ∀ᶠ i in atTop, Ranked 2 (twoWidths (atRoot i)) i (D i)) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) :=
  by_rank twoWidths twoWidths_fits hl ParityGrid.twoWidths_room
    (by simpa only [one_mul] using rate_three 1) P D hD ht

theorem interactive (hl : Hard twoWidths) (P : Polynomial ℕ) (D : ∀ i, ViewObserver i)
    (hD : Small D P) (ht : ∀ᶠ i in atTop, Interactive 2 (twoWidths (atRoot i)) i (D i)) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) :=
  three_levels hl P D hD (ht.mono fun _ hi ↦ protocol hi)

theorem combined (hl : Hard twoWidths) :
    Reusable fresh ∧ Through fresh 14 ∧
    ∀ (P : Polynomial ℕ) (D : ∀ i, ViewObserver i), Small D P →
      (∀ᶠ i in atTop, Interactive 2 (twoWidths (atRoot i)) i (D i)) →
        negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  obtain ⟨hr,ht⟩ := PrecisionGates.twoWidths_family hl
  exact ⟨hr,ht,interactive hl⟩

end

/-! ## A single protocol leaf for all the previously exposed words -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "offer" => ViewObserver k

local notation "Mask" => PlantedMasks.Mask k
local notation "T" => (@Finset.univ (Fin (dimension k)) _)
local notation "Words" => Fin (dimension k) → Fin (dimension k) → ZMod (modulus k)

theorem row (a : ℕ) (E : Fin N → Words) (A : Mask) (i : Fin N) :
    expose k T ((A + RelativeMask.masks k (action k a) E) i) = expose k T (A i) ∧
    ParityGrid.through k a ((A + RelativeMask.masks k (action k a) E) i) =
      ParityGrid.through k a (A i) :=
  hidden k a (E i) (A i)

theorem reads (a d : ℕ) (D : offer) (h : ParityGrid.Reads k a D) :
    Interactive a d k D := by
  intro X
  refine ⟨1,Nat.one_le_iff_ne_zero.mpr (by unfold budget; positivity),?_⟩
  let p := fun E ↦ localTest k (action k a) D X E 0
  have he : localTest k (action k a) D X =
      fun E F ↦ p E * (fun _ : Words ↦ (1:ℝ)) F := by
    funext E F
    have ht := hidden k a F X.2
    have hh := h (X.1 + RelativeMask.masks k (action k a) E) _ _ ht.1 ht.2
    obtain ⟨A,b⟩ := X
    simp only [p,localTest,test,move,Prod.mk_add_mk,map_zero,add_zero,mul_one]
    rw [hh]
  rw [he]
  exact Mask.Protocol.leaf p _

end

end FormalProof4FHE.LWE.GSWOneCircular.GridRank
