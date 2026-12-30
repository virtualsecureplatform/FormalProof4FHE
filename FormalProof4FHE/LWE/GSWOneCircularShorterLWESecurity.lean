import FormalProof4FHE.LWE.GSWOneCircularShorterLWEProjection

/-! # A logarithmic dimension change in outer binary LWE -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ShorterLWE
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction hiding fixed
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open IntervalCover (noise)
open DigitSlice (Observers)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open StoredParity.Circuit.Correction.Worst.Padding
open FormalProof4FHE.BlockBinary

open FreeSet (aux)

open SeedEnvelope (original)

open Tangent.Clique.Direct.Flip.Original (size)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open HighWord (hi)

open Tangent.Clique.Direct.Reorder.Block.Fixed Extrapolate GSWQuadraticPreimage

/-! ## Exact loss for deleting secret coordinates -/

section
variable {q n m u r w : ℕ} [NeZero q]
variable (η : ProbComp (ZMod q)) (e : Fin u ⊕ Fin r ≃ Fin n)
local notation "Test" => BatchTranscript (ZMod q) u m → ProbComp Bool
local notation "tiny" => ($ᵗ (BatchTranscript (ZMod q) u m))
local notation "allRows" => ($ᵗ (BatchTranscript (ZMod q) n m))
local notation "law" a:arg => LearningWithErrors.distr (binary a m η)

theorem signed (F : Test) :
    score (law n) (F ∘ drop e) - score allRows (F ∘ drop e) =
      (score (law u) F - score tiny F) / 2^r := by
  rw [BlockLWE.average,BlockLWE.split e,fair,
    ← Fintype.expect_const (ι := Bits r) (score tiny F),← Finset.expect_sub_distrib,
    Fintype.expect_eq_sum_div_card,Finset.sum_eq_single (empty r)]
  · simp only [zero,BlockLWE.average,Fintype.expect_const,Bits,Fintype.card_fun,Fintype.card_bool,
      Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
  · intro b _ hb
    simp only [active η e _ b hb,Fintype.expect_const,sub_self]
  · simp

theorem exact_loss (F : Test) :
    LearningWithErrors.realAdvantage (binary u m η) F = 2^r *
      LearningWithErrors.realAdvantage (binary n m η) (F ∘ drop e) := by
  rw [BlockLWE.comparison,BlockLWE.comparison,signed,abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^r)]
  field_simp

end

/-! ## A logarithmic reduction of the assumed dimension -/

section
variable {J D U : ℕ → ℕ}

theorem reduce (hl : OuterLWE.Secure J D) (T : Polynomial ℕ)
    (hd : ∀ᶠ i in atTop, U i ≤ D i ∧ 2^(D i - U i) ≤ T.eval i) :
    OuterLWE.Secure J U := by
  intro P f hf
  choose g hg hm using OuterLWE.maximum J D P
  refine negligible_of_eventuallyLE ?_ (scaled T (hl P g hg))
  filter_upwards [hd] with i hi
  apply ENNReal.ofReal_le_ofReal
  let e := BlockLWE.coords hi.1
  have ht := hm i _ (size e (hf i))
  have he : OuterLWE.gap (narrow (J i)) (f i) =
      (2:ℝ)^(D i-U i) * OuterLWE.gap (narrow (J i)) (f i ∘ drop e) :=
    exact_loss _ e (fun X ↦ pure (f i X))
  rw [he]
  have hn : 0 ≤ OuterLWE.gap (narrow (J i)) (f i ∘ drop e) := by
    rw [OuterLWE.gap,BlockLWE.comparison]
    exact abs_nonneg _
  exact mul_le_mul (by exact_mod_cast hi.2) ht hn (by positivity)

theorem log (hl : OuterLWE.Secure J D) (a : ℕ)
    (hd : ∀ᶠ i in atTop, U i ≤ D i ∧ D i - U i ≤ a * PrecisionBudget.span i) :
    OuterLWE.Secure J U := by
  refine reduce hl ((Polynomial.X+1)^a) ?_
  filter_upwards [hd] with i hi
  refine ⟨hi.1,(Nat.pow_le_pow_right (by decide : 0 < 2) hi.2).trans ?_⟩
  rw [mul_comm a,pow_mul,Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_X,
    Polynomial.eval_one]
  exact Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (Nat.succ_ne_zero i)) _

end

/-! ## More than the lower word under the original auxiliary assumption -/

section
local notation "regular" => OuterLWE.Secure FreeSet.index aux

variable {r : ℕ → ℕ}

theorem iff_aux (a : ℕ) (hr : ∀ᶠ i in atTop, r i ≤ a * PrecisionBudget.span i) :
    regular ↔ OuterLWE.Secure FreeSet.index (fun i ↦ aux i - r i) := by
  constructor
  · intro hl
    refine log hl a ?_
    filter_upwards [hr] with i hi
    exact ⟨Nat.sub_le _ _,by omega⟩
  exact fun h ↦ BlockLWE.larger h (Eventually.of_forall fun _ ↦ Nat.sub_le _ _)

theorem labeled (hl : regular) (a : ℕ) (P T : Polynomial ℕ) (F : SquarePad.Readers)
    (hf : SquarePad.Efficient P F)
    (hg : ∀ᶠ i in atTop, r i ≤ a * PrecisionBudget.span i ∧
      ∃ hr : r i ≤ aux i, PrefixLists.Extra i hr (T.eval i) (F i)) : SquarePad.Near F := by
  refine PrefixLists.labeled (r := r)
    ((iff_aux a (hg.mono fun _ h ↦ h.1)).mp hl) P T F hf ?_
  filter_upwards [hg] with i hi
  obtain ⟨h,he⟩ := hi.2
  exact ⟨Nat.add_sub_of_le h,h,he⟩

theorem compiled (hl : regular) (a : ℕ) (P T : Polynomial ℕ) (F : Observers)
    (hf : Small F P)
    (hg : ∀ᶠ i in atTop, r i ≤ a * PrecisionBudget.span i ∧
      ∃ hr : r i ≤ aux i, PrefixLists.Extra i hr (T.eval i) (SquarePad.read i (F i))) :
    DigitSlice.Secure noise F :=
  (SquarePad.compiled hl P F hf).mpr
    (labeled hl a _ T _ (PrefixPrivacy.size P F hf) hg)

end

end FormalProof4FHE.LWE.GSWOneCircular.ShorterLWE
