import FormalProof4FHE.LWE.GSWOneCircularInsideBudgetSecurity

/-! # Selecting the unused bits directly on the original stored input -/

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

/-! ## Moving the two endpoints of a digit through an arbitrary choice of columns -/

section

variable (k : ℕ)
local notation "offer" => ViewObserver k

local notation "Obs" => HelperEntropy.Observation k

local notation "Col" => Fin (count k)
local notation "ac" => NativeParity.accept

local notation "Slot" => Option (Fin (dimension k))
local notation "inc" => IntervalBits.bump k

local notation "CP" => Fin (count k) × Fin (width k)

variable {h : ℕ}

variable {d : ℕ} {J : Type}

local notation "rawT" => liftObserver (native k) (dimension k) (publicSamples k)

variable {L : Type} [Fintype L]

local notation "wordAt" => IntervalBits.word k
local notation "unpackY" => IntervalCover.Circuit.Gates.Decode.unpack (native k) (publicSamples k)
local notation "spliced" α:arg y:arg X:arg => Affine.Digits.Splice.select k α X
  (IntervalCover.Circuit.Gates.Decode.unpack (native k) (publicSamples k) y)

variable (B : Fin (count k) → Bool) (y : StoredParity.Circuit.View k)

theorem value (X : Obs) (a : Slot) (c : Col) :
    wordAt (spliced B y X) a c =
      if B c then wordAt X a c else wordAt (unpackY y) a c := by
  cases a <;> simp only [IntervalBits.word,Affine.Digits.Splice.select,Matrix.of_apply]

theorem shift (X : Obs) (r : Slot) (p : CP) :
    spliced B y (X + inc r p.1 p.2.val) =
      if B p.1 then spliced B y X + inc r p.1 p.2.val else spliced B y X := by
  apply ProductColumns.word_ext
  intro a c
  split
  · rw [value,cell,cell,value]
    split_ifs <;> simp_all only [add_zero]; grind
  rw [value,cell,value]
  split_ifs <;> simp_all only [add_zero]; grind

theorem decision (D : offer) (X : Obs) :
    ac (rawT (combined k B D y)) X = ac (rawT D) (spliced B y X) := by
  simp only [NativeParity.accept,liftObserver,NativeAux.combined,
    NativeAux.combine,unpack,readView_storeTranscript]

theorem free (D : offer) (f : (Obs) → J) (j : J) (p : CP) (r : Slot)
    (hf : B p.1 = true → Free k (rawT D) f j p r) :
    Free k (rawT (combined k B D y)) (fun X ↦ f (spliced B y X)) j p r := by
  intro X hx X' hm
  dsimp only at hm ⊢
  have he := shift k B y X r p
  rw [decision,decision]
  cases hp : B p.1 with
  | false =>
    simp only [X',he,hp,Bool.false_eq_true,ite_false,and_self]
  | true =>
    have ht : digit k (spliced B y X) r p.1 p.2.val = false := by
      simpa only [digit,value,hp,ite_true] using hx
    rw [ite_eq_left hp] at he
    dsimp only [X'] at hm ⊢
    rw [he] at hm ⊢
    exact hf hp _ ht hm

end

/-! ## A bit condition directly on the original stored input -/

section

variable (k : ℕ)
local notation "offer" => ViewObserver k
local notation "Store" => StoredParity.Circuit.View k

local notation "Obs" => HelperEntropy.Observation k

local notation "Rows" => Finset (Fin (dimension k))

local notation "Bit" => Fin (width k)

local notation "CP" => Fin (count k) × Fin (width k)

local notation "SetC" => Finset (Fin (count k))

local notation "pool" h:arg => Option (Limited (dimension k) h)

variable {h : ℕ}

variable {d : ℕ} {J : Type}

local notation "rawT" => liftObserver (native k) (dimension k) (publicSamples k)

variable {L : Type} [Fintype L]

local notation "spliced" α:arg y:arg X:arg => Affine.Digits.Splice.select k α X
  (IntervalCover.Circuit.Gates.Decode.unpack (native k) (publicSamples k) y)
local notation "inner" => InternalCounts.active k

def Enough (T : Rows) (D : offer) (f : (Obs) → J) (j : J) (p : CP) (h : ℕ) :=
  Free k (rawT D) f j p none ∨
    h ≤ (T ∩ UniformCover.rows k (rawT D) f j p).card

/-- Charge a complete column only for high products within the chosen set. -/
noncomputable def full (T : Rows) (D : offer) (f : (Obs) → J) (j : J) (h : ℕ) : SetC :=
  Finset.univ.filter (fun c ↦ inner T c = true ∧
    ∃ b : Bit, cutoff k ≤ b.val ∧ ¬ Enough k T D f j (c,b) h)

def Access (T : Rows) (D : offer) (d h : ℕ) :=
  ∃ (J : Type) (_ : Fintype J) (f : (Obs) → J), ∀ j, (full k T D f j h).card ≤ d

theorem rule (T : Rows) (D : offer) (f : (Obs) → J) (j : J) (p : CP)
    (hc : inner T p.1 = true) (hp : p.1 ∉ full k T D f j h)
    (ht : cutoff k ≤ p.2.val) : Enough k T D f j p h := by
  by_contra he
  exact hp (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc,p.2,ht,he⟩)

theorem obtain_rows (T : Rows) (D : offer) (f : (Obs) → J) (j : J) (p : CP) (h : ℕ)
    (y : Store) :
    ∃ U : pool h, Inside k T U ∧
      (p.1 ∉ full k T D f j h → cutoff k ≤ p.2.val →
        let F := rawT (combined k (inner T) D y)
        let g := fun X ↦ f (spliced (inner T) y X)
        match U with
        | none => Free k F g j p none
        | some R => ∀ i ∈ R.val, Free k F g j p (some i)) := by
  by_cases hm : inner T p.1 = true → p.1 ∉ full k T D f j h →
      cutoff k ≤ p.2.val → Free k (rawT D) f j p none
  · exact ⟨none,trivial,fun hp hb ↦ free k _ y D f j p none (fun hc ↦ hm hc hp hb)⟩
  push Not at hm
  obtain ⟨hc,hp,hb,hn⟩ := hm
  have ha := (rule k T D f j p hc hp hb).resolve_left hn
  obtain ⟨U,hu,he⟩ := Finset.exists_subset_card_eq ha
  refine ⟨some ⟨U,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he.le⟩⟩,?_,?_⟩
  · exact ⟨fun _ hi ↦ (Finset.mem_inter.mp (hu hi)).1,he⟩
  exact fun _ _ i hi ↦ free k _ y D f j p (some i) fun _ ↦
    (Finset.mem_filter.mp (Finset.mem_inter.mp (hu hi)).2).2

theorem transfer (hk : 1 ≤ k) (T : Rows) {D : offer} (ha : Access k T D d h) :
    InsideRows.Access k T D d h := by
  obtain ⟨J,_,f,hf⟩ := ha
  intro y
  choose u hu using fun j p ↦ obtain_rows k T D f j p h y
  let g := fun X ↦ f (spliced (inner T) y X)
  let A : Plan k J d h :=
    ⟨g,fun j ↦ ⟨full k T D f j h,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf j⟩⟩,u⟩
  have hv : Valid k A (rawT (combined k (inner T) D y)) :=
    fun j p ↦ (hu j p).2
  exact ⟨_,fun X p ↦ (hu (g X) p).1,ColumnEnergy.witness k hk A _ hv⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.InternalRecords
