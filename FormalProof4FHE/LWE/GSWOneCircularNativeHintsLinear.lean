import FormalProof4FHE.LWE.GSWOneCircularNativeHintsMessages

/-! # Linearizing every GSW product with a known endpoint -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeHints
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open HelperEntropy
open BoundedMoment
open StoredParity.Circuit
open GSWMixedStoredView
open Mini.Remix (atRoot smaller)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open GSWStoredSecurityView
open IntervalCover.Circuit.Gates.Decode
variable (k : ℕ)
local notation "N" => dimension k

open Mini.Remix.Roll.Wet.Public (uniformRate)
local notation "Obs" => HelperEntropy.Observation k
local notation "Ks" => Bits (dimension k)
local notation "Mask" => PlantedMasks.Mask k

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe observe_mark observe_blank
  accepted zero_bound toZero difference discrepancy blank original)
open Tangent.Clique.Direct.Complement (zero_score real_score)
local notation "pub" => publicSamples k
local notation "g" => native k

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (Index Products LinearPart
  product levelRow gadgetBlock signal_product at_level at_public message replaceMessage)
local notation "Wg" => TFHE.Gadget.Base.Parameters.levels (native k)
local notation "Y" => Fin (count k) → ZMod (modulus k)
local notation "Q" => StoredParity.signal (native k) pub
local notation "row" => publicColumn (native k) (n := N) (p := pub)

def internal (T : Finset (Fin N)) (i : Index k) : Prop :=
  Fin.cases False (fun j ↦ i.1 ∈ T ∧ j ∈ T ∧ i.1 ≠ j) i.2

def linear (T : Finset (Fin N)) (l : Label k T) : LinearPart k := fun i ↦
  Fin.cases (Pi.single i.1 1) (fun j ↦
    if i.1 = j then Pi.single i.1 1
    else if i.1 ∈ T then Pi.single i.1 (binaryEmbed (restore k T l) j)
    else Pi.single j (binaryEmbed (restore k T l) i.1)) i.2

def proxy (T : Finset (Fin N)) (s : Ks) : Products k :=
  linear k T (record k T s) *ᵥ binaryEmbed s

theorem proxy_eq (T : Finset (Fin N)) (s : Ks) (i : Index k) :
    proxy k T s i = if internal k T i then 0 else product k s i := by
  rcases i with ⟨u,v⟩
  change linear k T (record k T s) (u,v) ⬝ᵥ binaryEmbed s = _
  cases v using Fin.cases with
  | zero =>
    cases hs : s u <;>
      simp [linear,single_dotProduct,binaryEmbed,hs,internal,product,Worst.PublicRelation.Lifted.factor]
  | succ j =>
    by_cases hu : u = j
    · subst j
      cases hs : s u <;>
        simp [linear,single_dotProduct,binaryEmbed,hs,internal,product,Worst.PublicRelation.Lifted.factor]
    by_cases ht : u ∈ T
    · by_cases hj : j ∈ T
      · simp [linear,binaryEmbed,hu,ht,hj,inside,internal]
      cases hs : s u <;> cases hy : s j <;>
        simp [linear,single_dotProduct,binaryEmbed,hu,ht,hj,outside,hs,hy,internal,product,Worst.PublicRelation.Lifted.factor]
    cases hs : s u <;> cases hy : s j <;>
      simp [linear,single_dotProduct,binaryEmbed,hu,ht,outside,hs,hy,internal,product,Worst.PublicRelation.Lifted.factor]

def body (T : Finset (Fin N)) (s : Ks) : Y := gadgetBlock k *ᵥ proxy k T s

theorem public_eq (T : Finset (Fin N)) (s : Ks) (j : Fin pub) :
    body k T s (row j) = Q s (row j) := by
  rw [body,← signal_product,at_public,at_public]

theorem level_eq (T : Finset (Fin N)) (s : Ks) (i : Index k) (d : Fin Wg)
    (hi : ¬internal k T i) :
    body k T s (levelRow k i d) = Q s (levelRow k i d) := by
  rw [body,← signal_product,at_level,at_level,proxy_eq,ite_eq_right hi]

theorem level_zero (T : Finset (Fin N)) (s : Ks) (i : Index k) (d : Fin Wg)
    (hi : internal k T i) :
    body k T s (levelRow k i d) = 0 := by
  rw [body,at_level,proxy_eq,ite_eq_left hi,mul_zero]

/-! ## A fixed-secret formula for stored GSW observations -/

noncomputable def observeBody (d : ViewObserver k) (s : Ks) (v : Y) :=
  Extrapolate.score (translated k s (0,v)) d

theorem observe_body (d : ViewObserver k) (s t : Ks) :
    observe k d s t = observeBody k d s (gadgetBlock k *ᵥ message k t s) := by
  unfold Worst.PublicRelation.Lifted.observe observeBody Extrapolate.score
  apply congrArg ENNReal.toReal
  apply probOutput_congr rfl
  simp only [fixedRealView,GSWBinaryRandomization.realView,translated,Tangent.Twin.fixed,
    map_eq_bind_pure_comp,Function.comp_def,bind_assoc]
  refine evalDist_bind_congr' _ fun A ↦ ?_
  refine evalDist_bind_congr' _ fun e ↦ ?_
  apply congrArg evalDist
  apply congrArg d
  apply congrArg (storeTranscript g)
  change replaceMessage k s t (A,binaryEmbed s ᵥ* A + Q s + e) =
    (A,binaryEmbed s ᵥ* A + e) + (0,gadgetBlock k *ᵥ message k t s)
  simp only [replaceMessage,Prod.mk_add_mk,add_zero]
  exact Prod.ext rfl (by dsimp; abel)

theorem genuine_body (d : ViewObserver k) (s : Ks) :
    observe k d s s = observeBody k d s (Q s) := by
  rw [observe_body,← signal_product]
  rfl

theorem translate_body (d : ViewObserver k) (s : Ks) (A : Mask) (v : Y) :
    observeBody k d s (binaryEmbed s ᵥ* A + v) =
      Extrapolate.score (translated k s (-A,v)) d := by
  unfold observeBody Extrapolate.score
  apply congrArg ENNReal.toReal
  apply probOutput_congr rfl
  simp only [translated,Tangent.Twin.fixed,map_eq_bind_pure_comp,Function.comp_def,
    bind_assoc]
  let J := Equiv.addRight A
  conv_rhs => rw [← evalDist_bind_bijective_uniform_cross J J.bijective]
  refine evalDist_bind_congr' _ fun B ↦ ?_
  refine evalDist_bind_congr' _ fun e ↦ ?_
  apply congrArg evalDist
  apply congrArg d
  apply congrArg (storeTranscript g)
  simp only [Prod.mk_add_mk,J,Equiv.coe_addRight,add_zero,add_neg_cancel_right,vecMul_add]
  exact Prod.ext rfl (by dsimp; abel)

def adjust (T : Finset (Fin N)) (l : Label k T) : Obs :=
  (-(gadgetBlock k * linear k T l).transpose,0)

theorem proxy_body (T : Finset (Fin N)) (d : ViewObserver k) (s : Ks) :
    observeBody k d s (body k T s) =
      Extrapolate.score (translated k s (adjust k T (record k T s))) d := by
  rw [adjust,← translate_body,add_zero,vecMul_transpose,body,proxy,mulVec_mulVec]

/-! ## Choosing an affine body signal from the secret hint -/

theorem affine_messages (hl : Hard dimension) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (L : Type) [Fintype L], 2 * Fintype.card L ≤ NativeHints.budget i →
        ∀ (a : Bits (dimension i) → L) (A : L → PlantedMasks.Mask i)
          (b : L → Affine.Body i) (d : L → ViewObserver i),
        (∀ l, Mixture (StoredParity.Circuit.wires i) (d l) (P.eval i)) →
        (𝔼 s, |observeBody i (d (a s)) s (binaryEmbed s ᵥ* A (a s) + b (a s)) -
          observe i (d (a s)) s (blank i)|) ≤ ε i := by
  obtain ⟨ε,he,h⟩ := stored_bound hl P
  refine ⟨_,negligible_ofReal_add he he,?_⟩
  filter_upwards [h] with i hi
  intro L _ ht a A b d hd
  refine le_trans ?_ (add_le_add (hi L ht a (fun l ↦ (-A l,b l)) d hd)
    (hi L ht a (fun _ ↦ stamp (native i) (publicSamples i) (blank i)) d hd))
  rw [← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro s _
  rw [translate_body,as_message]
  exact (abs_sub_le _ _ _).trans (add_le_add le_rfl (abs_sub_comm _ _).le)

noncomputable def comparison (T : Finset (Fin N)) (d : ViewObserver k) :=
  𝔼 s, |observeBody k d s (body k T s) - observe k d s (blank k)|

theorem comparison_small (hl : Hard dimension) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (T : Finset (Fin (dimension i))), reserve i ≤ T.card →
      ∀ d : ViewObserver i, Mixture (StoredParity.Circuit.wires i) d (P.eval i) →
        comparison i T d ≤ ε i := by
  obtain ⟨ε,he,h⟩ := affine_messages hl P
  refine ⟨ε,he,?_⟩
  filter_upwards [h] with i hi
  intro T ht d hd
  have hx := hi _ (labels_fit i T ht) (record i T)
    (fun l ↦ (gadgetBlock i * linear i T l).transpose) (fun _ ↦ 0) (fun _ ↦ d) (fun _ ↦ hd)
  simpa only [comparison,body,proxy,mulVec_mulVec,add_zero,vecMul_transpose] using hx

end FormalProof4FHE.LWE.GSWOneCircular.NativeHints
