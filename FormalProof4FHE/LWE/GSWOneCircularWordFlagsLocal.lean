import FormalProof4FHE.LWE.GSWOneCircularSparseSelectSecurity

/-! # Local comparison under a per-column word protocol -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.WordFlags
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix
  (atRoot)
open NativeParity (offset)
open NativePatch (patch)
open NativeInterior (tagged)
open Switch.Slice (whole)
open NativeLibrary (Free)
open NativeWord (select)
open WordBudget (budget Split words_pos)
open SparseSelect (selected Restores allowance)
open DigitSchedule (Cheap)
open DigitSlice (Observers Secure)
open Finset

/-! ## Restoring the products inside a flag-free block -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "q" => modulus k
local notation "Cells" => Finset (Fin (dimension k))
local notation "Ks" => Bits (dimension k)
local notation "Col" => Fin (count k)
local notation "Label" => Switch.tag (native k) (publicSamples k) (whole (dimension k))

theorem active (A : Cells) (s : Ks) (c : Col)
    (h : offset s (patch k A (binaryEmbed s)) c ≠ 0) :
    ∃ u z, Label c = some (u,z) ∧ (Half.pair u).1 ∈ A ∧ (Half.pair u).2 ∈ A := by
  rw [NativePatch.patch_offset] at h
  revert h
  refine NativePad.columns k (P := fun b ↦ -(binaryEmbed s ⬝ᵥ
    NativePatch.put k A (binaryEmbed s) b) ≠ 0 →
      ∃ u z, Label b = some (u,z) ∧ (Half.pair u).1 ∈ A ∧ (Half.pair u).2 ∈ A) ?_ ?_ c
  · intro a
    simp [NativePatch.public_slot]
  intro i r l
  cases r using Fin.cases with
  | zero => simp [NativePatch.body_slot]
  | succ j =>
    rw [NativePatch.mask_slot]
    split
    next hh =>
      obtain ⟨hi,hj,hne⟩ := hh
      obtain ⟨z,hz⟩ := tagged k i j hne l
      refine fun _ ↦ ⟨_,z,hz,?_⟩
      rw [Triangle.slot,Half.pair_rank]
      rcases lt_or_gt_of_ne hne with h'|h'
      · simp [min_eq_left h'.le,max_eq_right h'.le,hi,hj]
      simp [min_eq_right h'.le,max_eq_left h'.le,hi,hj]
    · simp

theorem shift {c : Col} {f : HelperEntropy.Observation k → ProbComp Bool}
    (h : Split (budget k) c f) (y : Col → ZMod q) :
    Split (budget k) c (NativePublic.shift (0,y) f) := by
  intro X
  have he (v : Fin N → ZMod q) :
      WordBudget.fill c X v + (0,y) = WordBudget.fill c (X+(0,y)) v := by
    have hx : (X+(0,y)).1 = X.1 := by rw [Prod.fst_add]; exact add_zero _
    apply Prod.ext
    · rw [Prod.fst_add]
      change (WordBudget.fill c X v).1 + 0 = _
      rw [add_zero]
      unfold WordBudget.fill
      rw [hx]
    rfl
  simpa only [NativeParity.accept,NativePublic.shift,he] using h (X+(0,y))

end

/-! ## Local comparison with unrestricted reads at flagged pairs -/

section

variable (k : ℕ)
local notation "Graph" => Finset (Triangle.Index (dimension k))
local notation "Flags" => StoredParity.Circuit.View k → Finset (Triangle.Index (dimension k))
local notation "Fn" => StoredParity.Circuit.View k → Bool
local notation "rawTest" f:arg => liftObserver (native k) (dimension k) (publicSamples k) f
local notation "tap" F:arg => fun x ↦ (pure (F x) : ProbComp Bool)
local notation "Label" => Switch.tag (native k) (publicSamples k) (whole (dimension k))
local notation "κ" => k+1

/-- Suppress the accepting paths where this pair was flagged.
For the others the column budget covers both acceptance and the report. -/
def Check (H : Flags) (f : Fn) :=
  ∀ c u z, Label c = some (u,z) → ∀ test : Graph → Bool,
    Split (budget k) c
      (rawTest (tap (selected k H f (fun G ↦ (!decide (u ∈ G)) && test G))))

theorem Check.restores (hk : 2^15 ≤ κ) {H : Flags} {f : Fn} (h : Check k H f) :
    Restores k H f (WordBudget.error k) := by
  intro A test ha
  rw [PrecisionGates.error_eq]
  apply WordBudget.average k hk
  intro s hs c hc
  obtain ⟨u,z,hc',hi,hj⟩ := active k A s c hc
  have he : selected k H f test = selected k H f (fun G ↦ (!decide (u ∈ G)) && test G) := by
    funext x
    by_cases hu : u ∈ H x
    · have hn : selected k H f test x ≠ true := fun hx ↦ ha x hx u hu hi hj
      rw [Bool.eq_false_iff.mpr hn]
      simp [SparseSelect.selected,hu]
    simp [SparseSelect.selected,hu]
  obtain ⟨e,he'⟩ := select s hs
  refine ⟨e,he',?_⟩
  unfold PrecisionGates.projected
  rw [he]
  exact (shift k (h c u z hc' test) _).local_form (words_pos k (by norm_num at hk; omega)) e

theorem nonnegative : 0 ≤ WordBudget.error k := by
  have := WordBudget.charge_nonneg k
  unfold WordBudget.error
  positivity

end

end FormalProof4FHE.LWE.GSWOneCircular.WordFlags
