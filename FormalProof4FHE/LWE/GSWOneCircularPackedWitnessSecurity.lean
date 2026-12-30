import FormalProof4FHE.LWE.GSWOneCircularPackedWitnessGrid

/-! # Checking packed witnesses on uniform inputs -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PackedWitness
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open IntervalCover (noise)
open DigitSlice (Observers)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open FreeSet (aux)

open CliquePacking (blockSize delta scoreGap pack)
open Interaction (Groups)
open PackingDegree (profile)

open Switch.Slice.Partial.Graph.Owners.Combined.Active renaming size_eq → dimension_eq

open ShiftReports (vote)
open NativeShift (shifted)
open PackedBlend (Reproduced)
open PackedRange (parameter)

/-! ## Testing a witness on the uniform game with one block hidden -/

section
variable (k : ℕ)
local notation "K" => (k+1)
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "Y" => Affine.Body k
local notation "modes" u:arg => Fin u → Finset (Fin (dimension k)) → Bits (dimension k)
local notation "Packs" u:arg => pack (dimension k) (blockSize k) (Fin u)
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "Hs" u:arg => Fin u → Finset (Fin (dimension k))

variable {u t b : ℕ} {ρ ε : ℝ}

def Certified (t b : ℕ) (ρ : ℝ) (a : modes u) (D : offer) :=
  ∃ (C : Type) (_ : Fintype C) (i : Fin u) (tag : (Hs u) → C)
      (B : (Hs u) → C → offer) (z : (Hs u) → C → Y),
    Fintype.card C ≤ K^StoredStar.radius k ∧
    (∀ H c, Mixture wire (B H c) b) ∧
    (𝔼 H ∈ Packs u, score fair (B (CliquePacking.hide i H) (tag H))) ≤ ρ ∧
    ∀ H ∈ Packs u, Covers k t a H D
      (shifted k (B (CliquePacking.hide i H) (tag H))
        (0,IntervalOrder.change k (H i) (a i (H i)) + z (CliquePacking.hide i H) (tag H)))

theorem transfer (hs : CliquePacking.Fits k u) (hu : SparseSigns.Bound k b ε)
    {a : modes u} {D : offer} (h : Certified k t b ρ a D) :
    ∃ g : Groups u → ℝ, Reproduced t g ∧ ∀ S,
      |profile k a (scoreGap k D) 0 S - g S| ≤ ε + ρ := by
  obtain ⟨C,hC,i,tag,B,z,hc,hb,hr,he⟩ := h
  let flag (H : Hs u) := B (CliquePacking.hide i H) (tag H)
  let v (H : Hs u) := IntervalOrder.change k (H i) (a i (H i)) + z (CliquePacking.hide i H) (tag H)
  let test (H : Hs u) := shifted k (flag H) (0,v H)
  obtain ⟨g,hg,hd⟩ := together k a D test he
  refine ⟨g,hg,fun S ↦ (hd S).trans ?_⟩
  have hp := CliquePacking.labeled k (by simpa using hs) hu hc i
    (fun H ↦ a i (H i)) tag z B hb
  refine (sub_le_iff_le_add.mp ?_).trans (add_le_add le_rfl hr)
  rw [← Finset.expect_sub_distrib]
  exact (Finset.expect_le_expect (fun H _ ↦ le_abs_self (scoreGap k (flag H) (v H)))).trans hp

def Sparse (r : ℕ) (f : Groups u → ℝ) :=
  ∃ (A : Type) (_ : Fintype A) (g : A → Groups u → ℝ) (T : A → Groups u),
    (∀ j, (T j).card ≤ r ∧ ∀ S, g j S = g j (S ∩ T j)) ∧ ∀ S, f S = ∑ j, g j S

omit k in
theorem reproduced {f : Groups u → ℝ} (h : Sparse (reach t) f) : Reproduced t f := by
  obtain ⟨A,hA,g,T,hg,he⟩ := h
  rw [funext he]
  simpa only [one_mul] using PackedBlend.linear Finset.univ (fun _ ↦ 1) g
    (fun j _ ↦ PackedBlend.depends (hg j).1 _ (hg j).2)

end

/-! ## Uniform exception tests for transcript-specific expansions -/

section
variable (k : ℕ)
local notation "offer" => ViewObserver k
local notation "modes" u:arg => Fin u → Finset (Fin (dimension k)) → Bits (dimension k)
local notation "regular" => OuterLWE.Secure FreeSet.index aux
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "O" => StoredView (native k) (dimension k) (publicSamples k)
local notation "Hs" u:arg => Fin u → Finset (Fin (dimension k))

variable {u t : ℕ}

theorem vote_bounds (D : offer) (X : O) : 0 ≤ vote D X ∧ vote D X ≤ 1 :=
  ⟨ENNReal.toReal_nonneg,
    (ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one).trans_eq ENNReal.toReal_one⟩

theorem range (a : modes u) (H : Hs u) (D : offer) (X : O) (S : Groups u) :
    |grid k a H D X S| ≤ 1 := by
  have hf : 0 ≤ score fair D ∧ score fair D ≤ 1 :=
    ⟨ENNReal.toReal_nonneg,(ENNReal.toReal_mono ENNReal.one_ne_top
      (show Pr[= true | fair >>= D] ≤ 1 from probOutput_le_one)).trans_eq ENNReal.toReal_one⟩
  have he := vote_bounds k (shifted k D (0,delta k a H S)) X
  rw [grid,abs_le]
  constructor <;> linarith

theorem flagged (a : modes u) (H : Hs u) (D E : offer)
    (h : ∀ X, vote E X < 1 → Sparse (reach t) (grid k a H D X)) :
    Covers k t a H D E := by
  intro X
  by_cases hx : vote E X < 1
  · refine ⟨_,reproduced (h X hx),fun S ↦ ?_⟩
    rw [sub_self,abs_zero]
    exact (vote_bounds k E X).1
  refine ⟨fun _ ↦ 0,PackedBlend.depends (T := ∅) (by simp) _ (fun _ ↦ rfl),fun S ↦ ?_⟩
  rw [sub_zero]
  exact (range k a H D X S).trans (le_of_not_gt hx)

end

section
local notation "regular" => OuterLWE.Secure FreeSet.index aux

theorem secure (hl : regular) (a : PackedRange.Signs) (P Q : Polynomial ℕ)
    (F : Observers) (hf : Small F P) {ρ : ℕ → ℝ}
    (hr : negligible (fun i ↦ ENNReal.ofReal (ρ i)))
    (hc : ∀ᶠ i in atTop, Certified i (parameter i) (Q.eval i) (ρ i) (a i) (F i)) :
    DigitSlice.Secure noise F := by
  obtain ⟨ε,he,hu⟩ := SparseSigns.uniform hl Q
  refine PackedRange.sequence hl a (negligible_ofReal_add he hr) P F hf ?_
  filter_upwards [PackedRange.ready,hc] with i hi hh
  exact transfer i (PackedRange.allowance i hi) (hu i) hh

theorem family (hl : regular) (a : PackedRange.Signs) (P Q : Polynomial ℕ)
    {ρ : ℕ → ℝ} (hr : negligible (fun i ↦ ENNReal.ofReal (ρ i))) :
    Operational.Reusable noise ∧ ∀ (F : Observers), Small F P →
      (∀ᶠ i in atTop, Certified i (parameter i) (Q.eval i) (ρ i) (a i) (F i)) →
        DigitSlice.Secure noise F :=
  ⟨Operational.interval_correct,fun F hf ↦ secure hl a P Q F hf hr⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.PackedWitness
