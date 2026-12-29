import FormalProof4FHE.LWE.GSWOneCircularFirstSampleDelay

/-! # One fresh LWE response with the other columns as side information -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.FirstSample
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open ActiveSet (Full)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FreeSet (aux)
open IntervalTriangle (Table signals)

def One := ∀ P : Polynomial ℕ,
  ∃ δ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
    ∀ᶠ k in atTop, 0 ≤ δ k ∧ ∀ F : ViewObserver k,
      Mixture (StoredParity.Circuit.wires k) F (P.eval k) → Only k F (δ k)

theorem first_iff : FirstPair.One ↔ One := by
  constructor
  · intro ht P
    obtain ⟨δ,hd,hv⟩ := ht P
    refine ⟨δ,hd,?_⟩
    filter_upwards [hv] with k hk
    refine ⟨hk.1,?_⟩
    intro F hf e i c _ hc
    rw [exact_gap]
    exact hk.2 F hf e c hc
  intro ht P
  obtain ⟨δ,hd,hv⟩ := ht P
  refine ⟨δ,hd,?_⟩
  filter_upwards [hv] with k hk
  refine ⟨hk.1,?_⟩
  intro F hf e c hc
  obtain ⟨i,hi⟩ := exists_row k c
  rw [← exact_gap k i]
  exact hk.2 F hf e i c hi hc
local notation "regular" => OuterLWE.Secure FreeSet.index aux

theorem full_iff (hl : regular) : Full ↔ One := (FirstPair.full_iff hl).trans first_iff

def Protected (Z : TableParity.Tags) := ∀ P : Polynomial ℕ,
  ∃ δ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
    ∀ᶠ k in atTop, 0 ≤ δ k ∧ ∀ F : Table k → ProbComp Bool,
      Mixture (signals k) F (P.eval k) →
        ∀ (i : Fin (aux k)) (c : Fin ((aux k).choose 2)), i.val = 0 → c.val = 0 →
          gap (sample i (narrow (FreeSet.index k)) (Z k)) (pulse k c) F ≤ δ k

abbrev All := Protected IntervalOrdinary.correction

theorem all_iff : FirstPair.All ↔ All := by
  constructor
  · intro ht P
    obtain ⟨δ,hd,hv⟩ := ht (FirstMask.budget P)
    refine ⟨_,negligible_ofReal_add hd hd,?_⟩
    filter_upwards [hv] with k hk
    refine ⟨add_nonneg hk.1 hk.1,?_⟩
    intro F hf i c _ hc
    change bias k i c F ≤ _
    rw [exact_half,two_mul]
    have hh := hk.2 _ (avg_fit k P i F hf) c hc
    exact add_le_add hh hh
  intro ht P
  obtain ⟨δ,hd,hv⟩ := ht (FirstMask.budget P)
  refine ⟨δ,hd,?_⟩
  filter_upwards [hv] with k hk
  refine ⟨hk.1,?_⟩
  intro F hf c hc
  obtain ⟨i,hi⟩ := exists_row k c
  rw [← exact_gap k i]
  exact hk.2 _ (fit k P i F hf) i c hi hc

theorem all (hl : regular) (hs : All) : Full := FirstPair.all hl (all_iff.mpr hs)

section

variable {k d n : ℕ}
local notation "R" => ZMod (modulus k)
local notation "Ys" => Fin n → ZMod (modulus k)
local notation "Tr" => BatchTranscript (ZMod (modulus k)) d n
local notation "Test" => BatchTranscript (ZMod (modulus k)) d n → ProbComp Bool
local notation "S" => batch (modulus k) d n (width k)
local notation "Tag" => Bits d → Fin n → ZMod (modulus k)
local notation "ideal" => ($ᵗ BatchTranscript (ZMod (modulus k)) d n)
local notation "fee" a:arg => FirstMask.gates d n (width k) a
variable (i : Fin d)

theorem cover (χ : ProbComp R) (Z : Tag) {a : ℕ} {δ : ℝ}
    (hn : TableParity.Near χ Z (fee (fee a)) δ) (v : Ys) (F : Test) (hf : Mixture S F a) :
    gap (sample i χ Z) v F ≤ δ+δ+(δ+δ) := by
  let G := fun X : Tr ↦ F (X+(0,v))
  have hg : Mixture S G (fee a) :=
    grow (NativeCoupled.compose _ (bundle (FirstMask.plus_size (0,v))) hf)
  have hF : Mixture S F (fee a) := by
    obtain ⟨I,hI,p,f,hp,ht,hu,he⟩ := hf
    exact ⟨I,hI,p,f,hp,ht,fun t ↦ (hu t).budget (by unfold FirstMask.gates; omega),he⟩
  unfold gap
  refine (abs_sub_le _ (score ideal F) _).trans (add_le_add ?_ ?_)
  · rw [unshifted,two_mul]
    have hh := hn _ (average_cost i hF)
    exact add_le_add hh hh
  rw [abs_sub_comm,← TableParity.translated F (0,v),unshifted,two_mul]
  have hh := hn _ (average_cost i hg)
  exact add_le_add hh hh

end

theorem protected_of_private {Z : TableParity.Tags} (hp : TableParity.Private Z) : Protected Z := by
  intro P
  obtain ⟨δ,hd,hv⟩ := TableParity.simultaneous hp (FirstMask.budget P)
  have hh := negligible_ofReal_add hd hd
  refine ⟨_,negligible_ofReal_add hh hh,Eventually.of_forall fun k ↦ ?_⟩
  have hn := add_nonneg (hv k).1 (hv k).1
  refine ⟨add_nonneg hn hn,?_⟩
  intro F hf i c _ _
  have ha := FirstMask.bound k P
  refine cover i _ _ (TableParity.near_le _ _ ?_ (hv k).2) (pulse k c) F hf
  unfold FirstMask.gates at *
  omega

theorem ordinary (hl : regular) : Protected 0 := protected_of_private (TableParity.ordinary hl)

end FormalProof4FHE.LWE.GSWOneCircular.FirstSample
