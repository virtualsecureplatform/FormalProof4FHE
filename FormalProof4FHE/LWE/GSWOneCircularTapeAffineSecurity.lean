import FormalProof4FHE.LWE.GSWOneCircularTapePrivacySecurity

/-! # Conditional simulations by a dense set of affine corrections -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.TapeAffine
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open DigitSlice (Observers)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FreeSet (aux)
open IntervalTriangle (Table signals)

open Sketch (accept)

open FirstMask (draw)

open SampleHash (mask)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open ExtraCircuit (reference)

open TapePrivacy (maskMean)

/-! ## Matching conditional mask averages by a tape-dependent injection -/

section

variable {k d n : ℕ}
local notation "Ys" => Fin n → ZMod (modulus k)
local notation "Tr" => BatchTranscript (ZMod (modulus k)) d n
local notation "Ks" => Bits d
local notation "Test" => BatchTranscript (ZMod (modulus k)) d n → ProbComp Bool

variable (χ : ProbComp (ZMod (modulus k))) (Z : Bits d → Fin n → ZMod (modulus k))
local notation "errs" => ProbComp.sampleIID n χ
variable (T : Finset (Fin n)) (c : Fin n)

variable (h : ZMod (modulus k))
local notation "reference" F:arg => score ($ᵗ BatchTranscript (ZMod (modulus k)) d n) F
local notation "shift" Y:arg F:arg => (fun X ↦ F (X + Y))
local notation "shifted" s:arg f:arg Y:arg F:arg => maskMean s (f + ProjectedTags.phase s Y) F

theorem translate (s : Ks) (f : Ys) (F : Test) (Y : Tr) :
    maskMean s f (shift Y F) = shifted s f Y F := by
  refine Fintype.expect_equiv (Equiv.addRight Y.1) _ _ fun A ↦
    congrArg (fun X ↦ accept (F X)) ?_
  refine Prod.ext rfl ?_
  simp only [draw,Prod.snd_add,ProjectedTags.phase,Equiv.coe_addRight,vecMul_add]
  abel

theorem unchanged (F : Test) (Y : Tr) :
    reference (shift Y F) = reference F := by
  simp only [score,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card]
  exact Fintype.expect_equiv (Equiv.addRight Y) _ _ (fun _ ↦ rfl)

variable {I : Type} [Fintype I]
local notation "Target" => Bits d → (Fin n → ZMod (modulus k)) → I → Fin n → ZMod (modulus k)

noncomputable def distance (g : Target) (F : Test) :=
  𝔼 i : I, 𝔼 s, expectation errs fun f ↦ |maskMean s (g s f i) F - reference F|

def Covered (g : Target) (F : Test) (b : ℕ) :=
  ∃ (L : Type) (_ : Fintype L), Fintype.card L ≤ Fintype.card I * b ∧
    ∃ Y : L → Tr, ∀ s f, ∃ e : I ↪ L, ∀ i,
      maskMean s (g s f i) F = shifted s f (Y (e i)) F

theorem sum_exchange {A : Type} [Fintype A] (P : ProbComp A) (f : I → A → ℝ) :
    (∑ i, expectation P (f i)) = expectation P (fun x ↦ ∑ i, f i x) := by
  simp only [expectation,Finset.mul_sum]
  exact Finset.sum_comm

theorem count [Nonempty I] {b : ℕ} {δ : ℝ} (hd : 0 ≤ δ) (g : Target) (F : Test)
    (hg : Covered g F b) (hp : ∀ Y : Tr, TapePrivacy.distance χ 0 (shift Y F) ≤ δ) :
    distance χ g F ≤ (b:ℝ)*δ := by
  obtain ⟨L,_,hc,Y,he⟩ := hg
  unfold distance
  rw [Fintype.expect_eq_sum_div_card,div_le_iff₀ (by positivity),mul_comm _ (Fintype.card I:ℝ),
    ← mul_assoc]
  have hu : ∑ l, TapePrivacy.distance χ 0 (shift (Y l) F) ≤ (Fintype.card I:ℝ)*b*δ := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (show (Fintype.card L:ℝ) ≤ Fintype.card I * b by
      exact_mod_cast hc) hd)
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun l _ ↦ hp (Y l))
  refine le_trans ?_ hu
  unfold TapePrivacy.distance
  rw [← Finset.expect_sum_comm,← Finset.expect_sum_comm]
  refine Finset.expect_le_expect fun s _ ↦ ?_
  simp only [sum_exchange,unchanged,translate,Pi.zero_apply,add_zero]
  unfold expectation
  refine Finset.sum_le_sum fun f _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  obtain ⟨e,h⟩ := he s f
  have hw : Finset.univ.map e ⊆ Finset.univ := Finset.subset_univ _
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hw (fun _ _ _ ↦ abs_nonneg _))
  rw [Finset.sum_map]
  simp only [h,le_refl]

end

/-! ## Bounding a conditional simulation by the ratio of its two domains -/

section
local notation "χ" i:arg => narrow (FreeSet.index i)
local notation "regular" => OuterLWE.Secure FreeSet.index aux
local notation "Test" i:arg => Table i → ProbComp Bool
local notation "Ks" i:arg => Bits (aux i)
local notation "Ys" i:arg => (Fin (Nat.choose (aux i) 2) → ZMod (modulus (FreeSet.index i)))
local notation "Z" i:arg => IntervalOrdinary.correction i

theorem secure (hl : regular) (P Q : Polynomial ℕ) :
    ∃ δ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
      ∀ᶠ i in atTop, 0 ≤ δ i ∧ ∀ (I : Type) (_ : Fintype I) (_ : Nonempty I)
        (g : Ks i → Ys i → I → Ys i) (F : Test i),
          Mixture (signals i) F (P.eval i) → Covered g F (Q.eval i) →
            distance (χ i) g F ≤ δ i := by
  obtain ⟨δ,hd,hp⟩ := TapePrivacy.ordinary hl (FirstMask.budget P)
  refine ⟨_,scaled Q hd,?_⟩
  filter_upwards [hp] with i hi
  have h0 := hi.1
  refine ⟨by positivity,fun _ _ _ g F hf hg ↦ count _ h0 g F hg (fun Y ↦ hi.2 _ ?_)⟩
  exact TableMoment.grow (ResponsePad.insert_cost Y hf) (CleanSample.budget_bound i P)

def Compiled (i : ℕ) (F : Test i) (a : ℕ) :=
  Covered (fun (s : Ks i) (f : Ys i) (_ : Unit) ↦ f + IntervalOrdinary.correction i s) F a

theorem conditional (hl : regular) (P Q : Polynomial ℕ) (F : ∀ i, Test i)
    (hf : ∀ i, Mixture (signals i) (F i) (P.eval i))
    (hc : ∀ᶠ i in atTop, Compiled i (F i) (Q.eval i)) :
    negligible (fun i ↦ ENNReal.ofReal (TapePrivacy.distance (χ i) (Z i) (F i))) := by
  obtain ⟨δ,hd,hp⟩ := secure hl P Q
  refine negligible_of_eventuallyLE ?_ hd
  filter_upwards [hp,hc] with i hi he
  apply ENNReal.ofReal_le_ofReal
  simpa only [distance,TapePrivacy.distance,Finset.expect_const Finset.univ_nonempty] using
    hi.2 Unit inferInstance inferInstance
      (fun s f _ ↦ f + IntervalOrdinary.correction i s) (F i) (hf i) he

theorem stored (hl : regular) (P Q : Polynomial ℕ) (F : Observers) (hf : Small F P)
    (hc : ∀ᶠ i in atTop, Compiled i (IntervalTriangle.observer i (F i)) (Q.eval i)) :
    DigitSlice.Secure IntervalCover.noise F := by
  apply (IntervalTriangle.comparison hl P F hf).mpr
  refine negligible_of_le ?_ (conditional hl (NativeTriangle.budget P) Q
    (fun i ↦ IntervalTriangle.observer i (F i)) (fun i ↦ IntervalTriangle.efficient i P _ (hf i)) hc)
  exact fun _ ↦ ENNReal.ofReal_le_ofReal
    ((TableMoment.marginal _ _ _).trans (TapePrivacy.controls _ _ _))

end

end FormalProof4FHE.LWE.GSWOneCircular.TapeAffine
