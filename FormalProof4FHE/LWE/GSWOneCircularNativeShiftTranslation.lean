import FormalProof4FHE.LWE.GSWOneCircularNativeCodeSelect

/-! # Moving the secret-dependent message in the fresh GSW game -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeShift
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open HelperEntropy
open NativeHints
open NativeAux

section

open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
  (observe observe_mark observe_blank blank)
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)
open Extrapolate (score)
open NativeBias (pay)
variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "S" => StoredParity.Circuit.wires k
local notation "pub" => publicSamples k
local notation "g" => native k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "offer" => ViewObserver k
local notation "loadView" => unpack (native k) (publicSamples k) (n := N)
local notation "uniformView" => GSWOneCircular.ideal (native k) N pub
local notation "Move" => Bits (dimension k) → HelperEntropy.Observation k

def shifted (D : offer) (z : Obs) : offer := fun X ↦ D (save (loadView X + z))

noncomputable def table (D : offer) (Z : Move) (X : Obs) (s : Ks) :=
  Pr[= true | D (save (X + Z s))].toReal

theorem shifted_gates (P : Polynomial ℕ) (D : offer) (hd : Mixture S D (P.eval k)) (z : Obs) :
    Mixture S (shifted k D z) ((queryPoly P).eval k) := by
  obtain ⟨I,hI,p,f,hp,ht,hf,he⟩ := hd
  refine ⟨I,hI,p,fun i X ↦ f i (save (loadView X + z)),hp,ht,?_,fun X ↦ he _⟩
  intro i
  have hh := (NativeHints.read_gates k P (f i) (hf i) z).subst loadView
  rw [show pull loadView {NativeHints.read k (f i) z} =
    {NativeHints.read k (f i) z ∘ loadView} from Set.image_singleton] at hh
  exact hh

theorem pay_eq (D : offer) (Z : Move) :
    pay k (fun s ↦ shifted k D (Z s)) = table k D Z := by
  funext X s
  simp only [pay,shifted,unpack,readView_storeTranscript,table]

theorem shift_ideal (D : offer) (z : Obs) :
    score uniformView (shifted k D z) = score uniformView D := by
  simp only [Extrapolate.score,GSWOneCircular.ideal,map_eq_bind_pure_comp,Function.comp_def,
    bind_assoc,LawfulMonad.pure_bind,shifted,unpack,readView_storeTranscript,
    BlockBinary.probOutput_bind_uniform_fintype_toReal]
  rw [← Fintype.expect_eq_sum_div_card,← Fintype.expect_eq_sum_div_card]
  exact Fintype.expect_equiv (Equiv.addRight z) _ _ fun _ ↦ rfl

theorem shift_blank (D : offer) (s : Ks) (z : Obs) :
    observe k (shifted k D z) s (blank k) =
      score (NativeHints.translated k s z) D := by
  have he : liftObserver g N pub (shifted k D z) = fun x ↦ D (save (x+z)) := by
    funext X
    simp only [liftObserver,shifted,unpack,readView_storeTranscript]
  rw [observe_blank,he]
  simp only [Extrapolate.score,
    NativeHints.translated,map_eq_bind_pure_comp,Function.comp_def,bind_assoc,LawfulMonad.pure_bind]

theorem shift_gap (D : offer) (Z : Move) :
    NativeProtocol.gap k (fun s ↦ shifted k D (Z s)) (blank k) =
    𝔼 s, |score (NativeHints.translated k s (Z s)) D - score uniformView D| := by
  simp only [NativeProtocol.gap,NativeProtocol.difference,shift_blank,shift_ideal]

def Correct (Z : Move) :=
  ∀ D s, observe k D s s = score (NativeHints.translated k s (Z s)) D

theorem message_correct : Correct k (stamp g pub) := fun D s ↦ as_message k D s s

theorem phase_correct (Z : Move)
    (h : ∀ s, (Z s).2 - binaryEmbed s ᵥ* (Z s).1 = StoredParity.signal g pub s) :
    Correct k Z := by
  intro D s
  rw [genuine_body,← h,show (Z s).2 - binaryEmbed s ᵥ* (Z s).1 =
    binaryEmbed s ᵥ* (-(Z s).1) + (Z s).2 by rw [vecMul_neg,sub_eq_add_neg,add_comm]]
  rw [translate_body,neg_neg,Prod.mk.eta]

theorem real_bound (D : offer) (Z : Move) (hz : Correct k Z) :
    NativeProtocol.realGap k D ≤
      NativeProtocol.gap k (fun s ↦ shifted k D (Z s)) (blank k) := by
  rw [NativeProtocol.realGap,Tangent.Clique.Direct.Complement.real_score,shift_gap]
  simp_rw [← hz D,observe_mark]
  conv_lhs => rhs; rhs; rw [← Finset.expect_const
    (s := (Finset.univ : Finset Ks)) Finset.univ_nonempty (score uniformView D)]
  rw [← Finset.expect_sub_distrib]
  exact Finset.abs_expect_le _ _

end

/-! ## Security from an equivalent placement of the same GSW signal -/

section

open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
  (observe observe_mark observe_blank blank)
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)
open Extrapolate (score)
open NativeBias (pay)
variable (k : ℕ)
local notation "offer" => ViewObserver k
local notation "Move" => Bits (dimension k) → HelperEntropy.Observation k

open NativeHybrid (Accurate)
open NativeCube (Enough)
open NativeCode (Select Pieces)
open BooleanRestriction (Average fee)
def Tested (D : offer) (α : ℝ) :=
  ∃ Z : Move, Correct k Z ∧ ∃ h : ℕ, Enough k h ∧ Accurate k h (table k D Z) α

theorem secure (hl : Hard dimension) (P : Polynomial ℕ)
    (D : ∀ i, ViewObserver i) (hd : Small D P) (α : ℕ → ℝ)
    (hα : negligible (fun i ↦ ENNReal.ofReal (α i)))
    (h : ∀ᶠ i in atTop, Tested i (D i) (α i)) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) := by
  obtain ⟨ε,hε,ht⟩ := NativeHybrid.family_bound hl (queryPoly P)
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add (negligible_ofReal_add hε hα)
    (NativeFlip.zero_to_ideal hl P D hd))
  filter_upwards [h,ht] with i hi hh
  obtain ⟨Z,hz,b,hb,ha⟩ := hi
  rw [← pay_eq] at ha
  apply ENNReal.ofReal_le_ofReal
  exact (NativeProtocol.original_gap i (D i)).trans (add_le_add
    ((real_bound i _ Z hz).trans (hh b hb _ (fun s ↦ shifted_gates i P _ (hd i) (Z s))
      (α i) ha (blank i))) le_rfl)

theorem pieces_secure (hl : Hard dimension) (P : Polynomial ℕ)
    (D : ∀ i, ViewObserver i) (hd : Small D P) (δ : ℕ → ℝ)
    (hδ : negligible (fun i ↦ ENNReal.ofReal (δ i)))
    (h : ∀ᶠ i in atTop, ∃ Z, Correct i Z ∧ Pieces i (table i (D i) Z) (δ i)) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) := by
  apply secure hl P D hd (fun i ↦ (1/2:ℝ)^i + (1/2:ℝ)^i + δ i)
    (negligible_ofReal_add (negligible_ofReal_add DiscreteGaussianTail.half_pow_negligible
      DiscreteGaussianTail.half_pow_negligible) hδ)
  filter_upwards [h,NativeCode.enough_zero] with i hi h0
  obtain ⟨Z,hz,ha⟩ := hi
  exact ⟨Z,hz,0,h0,NativeCode.comparison i ha⟩

theorem selected_secure (hl : Hard dimension) (P : Polynomial ℕ)
    (D : ∀ i, ViewObserver i) (hd : Small D P) (d : ℕ) (B : Polynomial ℕ)
    (h : ∀ᶠ i in atTop, ∃ Z, Correct i Z ∧
      Select i d (B.eval i) ((i+1)^4) (table i (D i) Z)) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) := by
  apply pieces_secure hl P D hd _ (BooleanRestriction.fee_negligible d B)
  filter_upwards [h,NativeSlice.vanishing_fraction 1 1,BooleanRestriction.fits d,
    NativeCode.rank_space d] with i hi hn hr hb
  rw [one_mul] at hn
  obtain ⟨Z,hz,ha⟩ := hi
  exact ⟨Z,hz,NativeCode.select_pieces i ha hn hr hb⟩

theorem bounded_secure (hl : Hard dimension) (P : Polynomial ℕ)
    (D : ∀ i, ViewObserver i) (hd : Small D P) (d : ℕ) (B : Polynomial ℕ)
    (h : ∀ᶠ i in atTop, ∃ Z, Correct i Z ∧
      ∀ X, Average (B.eval i) d (table i (D i) Z X)) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) := by
  apply selected_secure hl P D hd d B
  filter_upwards [h] with i hi
  obtain ⟨Z,hz,ha⟩ := hi
  exact ⟨Z,hz,Unit,inferInstance,fun _ ↦ Equiv.refl _,fun _ _ ↦ 1,
    fun _ ↦ table i (D i) Z,by simp; exact one_le_pow₀ (by decide),
    fun _ _ ↦ zero_le_one,by simp,fun _ ↦ ha,by simp⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeShift
