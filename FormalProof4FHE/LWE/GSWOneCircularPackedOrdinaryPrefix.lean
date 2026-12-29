import FormalProof4FHE.LWE.GSWOneCircularOuterPackingSecurity

/-! # Ordinary binary LWE for the zero matrix of packed additions -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PackedOrdinary
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open TFHE.NoiseBounds
open Mini.Remix (atRoot smaller)
open NativeTriangle (DimFamily)
open Recycle (rows encode)
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Shared.Bridge (prefix_law firstCols)
open PackedTriangle (Plan Ready source)
open Tangent.Twin (fixed)
open OuterPacking (scheme useDim)

/-! ## The ordinary law and the exact shift by the packed word -/

section

variable {q d n t w : ℕ} [NeZero q]
local notation "Q" => ZMod q
local notation "samp" r:arg => BatchTranscript (ZMod q) d r
local notation "Body" => Fin n → ZMod q
local notation "Test" => BatchTranscript (ZMod q) d n → ProbComp Bool
local notation "Tags" => Bits d → Fin n → ZMod q

def shift (b : Body) (X : samp n) : samp n := (X.1,X.2 + b)

theorem tagged (χ : ProbComp Q) (Z : Tags) (F : Test) :
    score (source χ Z) F = 𝔼 s, score (fixed χ n s) (F ∘ shift (Z s)) := by
  simp only [score,PackedTriangle.source,bind_assoc,LawfulMonad.pure_bind]
  rw [PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card]
  refine Finset.expect_congr rfl fun s _ ↦ ?_
  simp only [Tangent.Twin.fixed,bind_assoc,LawfulMonad.pure_bind,Function.comp_apply]
  rw [probOutput_congr rfl (evalDist_bind_bind_swap _ _ _),PartialSearch.event,
    PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card,
    ← Fintype.expect_eq_sum_div_card]
  refine Fintype.expect_equiv rows _ _ fun A ↦ ?_
  simp only [shift,encode,Recycle.batch,add_assoc]

theorem plain (χ : ProbComp Q) (F : Test) :
    score (source χ (0 : Tags)) F = 𝔼 s, score (fixed χ n s) F := by
  rw [tagged]
  have he : shift (d := d) (0 : Body) = id := by
    funext X
    simp [shift]
  simp only [Pi.zero_apply,he,Function.comp_id]

theorem ordinary (h : n ≤ t) (χ : ProbComp Q) (s : Bits d) (F : Test) :
    score (fixed χ t s) (F ∘ firstCols h) = score (fixed χ n s) F := by
  unfold score
  exact congrArg ENNReal.toReal (probOutput_congr rfl (prefix_law χ s h F))

theorem fair (h : n ≤ t) (F : Test) :
    score ($ᵗ samp t) (F ∘ firstCols h) = score ($ᵗ samp n) F := by
  simp only [score,Function.comp_apply,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card]
  exact AnchoredHint.prefix_average h (fun X ↦ Pr[= true | F X].toReal)

omit [NeZero q] in
theorem wires (h : n ≤ t) :
    Builds (batch q d t w) (pull (firstCols h) (batch q d n w)) 0 := by
  apply Builds.wires
  rintro _ ⟨_,⟨⟨i,j,k⟩,rfl⟩,rfl⟩
  exact ⟨(i,Fin.castLE h j,k),by cases i <;> rfl⟩

end

/-! ## Conditional binary LWE security for a variable number of wider rows -/

section

variable (u : AnchoredHint.Range) (r : ℕ → ℕ)
local notation "wire" i:arg => batch (modulus i) (u.dim i) (r i) (width i)
local notation "offer" i:arg => BatchTranscript (ZMod (modulus i)) (u.dim i) (r i) → ProbComp Bool
local notation "coin" i:arg s:arg => Tangent.Twin.fixed (narrow i) (r i) s
local notation "blank" i:arg => PackedTriangle.source (narrow i)
  (0 : Bits (u.dim i) → Fin (r i) → ZMod (modulus i))
local notation "one" i:arg F:arg => score ($ᵗ BatchTranscript (ZMod (modulus i)) (u.dim i) (r i)) F

theorem estimate (hl : Hard u.dim) (P J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ i, r i ≤ count i → ∀ (L : Type) [Fintype L], Fintype.card L ≤ J.eval i →
        ∀ (z : Bits (u.dim i) → L) (F : L → offer i),
          (∀ l, Mixture (wire i) (F l) (P.eval i)) →
          (𝔼 s, |score (coin i s) (F (z s)) - one i (F (z s))|) ≤ ε i := by
  obtain ⟨ε,he,h⟩ := NativeBlock.short_secure u.dim hl P J
  refine ⟨ε,he,?_⟩
  intro i hi L hL hj z F hf
  have ht := h i L hj z (fun l ↦ F l ∘ firstCols hi)
    (fun l ↦ by
      rw [← zero_add (P.eval i)]
      exact NativeCoupled.compose _ (wires hi) (hf l))
  simpa only [ordinary,fair] using ht

theorem untagged (hl : Hard u.dim) (hr : ∀ᶠ i in atTop, r i ≤ count i)
    (P : Polynomial ℕ) (F : ∀ i, offer i) (hf : ∀ᶠ i in atTop, Mixture (wire i) (F i) (P.eval i)) :
    negligible (fun i ↦ ENNReal.ofReal |score (blank i) (F i) - one i (F i)|) := by
  obtain ⟨ε,he,h⟩ := estimate u r hl P 1
  refine negligible_of_eventuallyLE ?_ he
  filter_upwards [hr,hf] with i hi hv
  apply ENNReal.ofReal_le_ofReal
  rw [plain,← Finset.expect_const (ι := Bits (u.dim i)) Finset.univ_nonempty (one i (F i)),
    ← Finset.expect_sub_distrib]
  exact (Finset.abs_expect_le _ _).trans
    (h i hi Unit (by simp) (fun _ ↦ ()) (fun _ ↦ F i) (fun _ ↦ hv))

end

end FormalProof4FHE.LWE.GSWOneCircular.PackedOrdinary
