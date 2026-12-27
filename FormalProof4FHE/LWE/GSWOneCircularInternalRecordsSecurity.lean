import FormalProof4FHE.LWE.GSWOneCircularInternalRecordsConditions

/-! # Adaptive use of high products within a short list of positions -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.InternalRecords
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open SpareColumns (Limited)
open Mini.Remix (atRoot)
open ColumnEnergy (allowance)
open TFHE.NoiseBounds
open InsideRows (Fits)
open FreshEntropy (reserve)
open PrecisionGates (twoWidths twoWidths_fits)
open IntervalBits (band)
open GSWQuadraticPreimageGSW
open UniformCover (Free)
open InsideRows (Inside)
open SpareColumns (Plan Valid)
open IntervalCover.Circuit.Gates.Decode (unpack)
open NativeAux (combined)
open IntervalBits (cell digit)

/-! ## Public samples, direct terms and the two indices of each product -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "offer" => ViewObserver k

local notation "Obs" => HelperEntropy.Observation k

local notation "Rows" => Finset (Fin (dimension k))

local notation "Pos" => Fin (dimension k)
local notation "Col" => Fin (count k)
local notation "Bit" => Fin (width k)

local notation "CP" => Fin (count k) × Fin (width k)

local notation "SetC" => Finset (Fin (count k))

variable {h : ℕ}

variable {d : ℕ} {J : Type}

variable {L : Type} [Fintype L]

local notation "inner" => InternalCounts.active k

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow)
local notation "Dig" => Fin (TFHE.Gadget.Base.Parameters.levels (native k))

theorem mem (T : Rows) (D : offer) (f : (Obs) → J) (j : J) (h : ℕ) (c : Col) :
    c ∈ full k T D f j h ↔
      inner T c = true ∧ ∃ b : Bit, cutoff k ≤ b.val ∧ ¬ Enough k T D f j (c,b) h := by
  rw [full,Finset.mem_filter,and_iff_right (Finset.mem_univ _)]

theorem public_free (T : Rows) (D : offer) (f : (Obs) → J) (j : J) (h : ℕ)
    (i : Fin (publicSamples k)) :
    publicColumn (native k) (n := N) (p := publicSamples k) i ∉ full k T D f j h := by
  intro ha
  have ht := ((mem k T D f j h _).mp ha).1
  simp [InternalCounts.active,NativeHints.address_public] at ht

theorem direct_free (T : Rows) (D : offer) (f : (Obs) → J) (j : J) (h : ℕ)
    (i : Pos) (b : Dig) :
    levelRow k (i,0) b ∉ full k T D f j h := by
  intro ha
  have ht := ((mem k T D f j h _).mp ha).1
  simp [InternalCounts.active,NativeHints.address_body] at ht

theorem product (T : Rows) (D : offer) (f : (Obs) → J) (j : J) (h : ℕ)
    (i l : Pos) (b : Dig) :
    levelRow k (i,l.succ) b ∈ full k T D f j h ↔
      (i ∈ T ∧ l ∈ T ∧ i ≠ l ∧ cutoff k ≤ b.val) ∧
      ∃ a : Bit, cutoff k ≤ a.val ∧ ¬ Enough k T D f j (levelRow k (i,l.succ) b,a) h := by
  exact (mem k T D f j h _).trans (and_congr_left' (InternalCounts.active_pair k T i l b))

theorem certify [Fintype J] (T : Rows) (D : offer) (f : (Obs) → J) (I : J → SetC)
    (hi : ∀ j, (I j).card ≤ d)
    (hh : ∀ j (p : CP), inner T p.1 = true → p.1 ∉ I j → cutoff k ≤ p.2.val →
      Enough k T D f j p h) : Access k T D d h := by
  refine ⟨J,inferInstance,f,fun j ↦ (Finset.card_le_card ?_).trans (hi j)⟩
  intro c hc
  obtain ⟨ht,b,hb,hn⟩ := (Finset.mem_filter.mp hc).2
  by_contra he
  exact hn (hh j (c,b) ht he hb)

end

/-! ## Security and reusable correctness for the original observer -/

section

local notation "Adv" k:arg d:arg =>
  advantage (native k) (dimension k) (publicSamples k) (fresh k) d

local notation "Sets" i:arg => Finset (Fin (dimension i))

def Eligible (D : ∀ i, ViewObserver i) :=
  ∀ᶠ i in atTop, ∃ T : Sets i, InsideBudget.threshold i ≤ T.card ∧
    Access i T (D i) (IntervalBits.band i) (InsideBudget.rows i)

theorem original (hl : Hard twoWidths) (P : Polynomial ℕ) (D : ∀ i, ViewObserver i)
    (hd : Small D P) (ha : Eligible D) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  apply InsideBudget.original hl P D hd
  filter_upwards [ha,eventually_ge_atTop 1] with i hi hk
  obtain ⟨T,ht,hf⟩ := hi
  exact ⟨T,ht,transfer i hk T hf⟩

theorem initial (hl : Hard twoWidths) (P : Polynomial ℕ) (D : ∀ i, ViewObserver i)
    (hd : Small D P) (ha : ∀ᶠ i in atTop, Access i (InsideBudget.initial i) (D i)
      (IntervalBits.band i) (InsideBudget.rows i)) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  apply original hl P D hd
  filter_upwards [InsideBudget.initial_size,ha] with i ht hi
  exact ⟨_,ht.ge,hi⟩

theorem combined (hl : Hard twoWidths) :
    Operational.Reusable fresh ∧ Operational.Through fresh 14 ∧
      ∀ (P : Polynomial ℕ) (D : ∀ i, ViewObserver i), Small D P → Eligible D →
        negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  obtain ⟨hc,hg⟩ := PrecisionGates.twoWidths_family hl
  exact ⟨hc,hg,original hl⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.InternalRecords
