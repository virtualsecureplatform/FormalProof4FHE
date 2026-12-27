import FormalProof4FHE.LWE.GSWOneCircularRelativeMaskAdvice

/-! # Security on relative words with interactive access to the remaining shifts -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.RelativeMask
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Mini.Remix (atRoot)
open LeftoverHash (binarySubsetSum)
open Extrapolate (score)
open PairBalance (test)
open NativeAux (compressedView)

/-! ## Shifts invisible in all relative words and fixed columns -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "testLaw" => NativeHints.translated k

local notation "sig" => StoredParity.signal (native k) (publicSamples k)
local notation "Y" => Affine.Body k

variable {G : Type} [AddCommGroup G] [Fintype G]

open NativeHints (upperPart lowerPart exposed expose observeBody body proxy adjust
  record Label reserve internalGap)
local notation "ker" t:arg => AddMonoidHom.ker (LinearMap.toAddMonoidHom (NativeHints.exposed k t))
local notation "set" => Finset (Fin (dimension k))

abbrev Direction (T : set) := ↥(ker T)

def includeShift (T : set) : Direction k T →+ Y := (ker T).subtype

def change (T : set) (s : Ks) : Direction k T :=
  ⟨upperPart k T s,NativeHints.cancel_upper k T s⟩

theorem zero (T : set) : change k T (fun _ ↦ false) = 0 := by
  let s : Ks := fun _ ↦ false
  have hb : body k T s = 0 := by
    have h0 : (binaryEmbed s : Fin N → ZMod (modulus k)) = 0 := by
      ext i
      simp [binaryEmbed,s]
    rw [body,proxy,h0,mulVec_zero,mulVec_zero]
  have hq : sig s = 0 := by
    rw [← Worst.PublicRelation.Lifted.signal_product]
    have h0 : Worst.PublicRelation.Lifted.product k s = 0 := by
      funext i
      simp [s,Worst.PublicRelation.Lifted.product,Worst.PublicRelation.Lifted.factor]
    rw [h0,mulVec_zero]
  refine Subtype.ext ?_
  change upperPart k T s = 0
  funext j
  rw [NativeHints.upper_apply,hb,hq]
  simp

theorem invisible (T : set) (y : Y) (w : Direction k T) :
    expose k T (y + includeShift k T w) = expose k T y := by
  rw [NativeHints.expose_add,show expose k T (includeShift k T w) = 0 from w.property,add_zero]

theorem offset (D : offer) (T : set) (s : Ks) (u : Y) :
    observeBody k D s (body k T s + u) =
    score (testLaw s (adjust k T (record k T s) + (0,u))) D := by
  rw [adjust,Prod.mk_add_mk,add_zero,zero_add,← NativeHints.translate_body,
    vecMul_transpose,body,proxy,mulVec_mulVec]

theorem internal (D : offer) (T : set) :
    internalGap k T D ≤ gap k (includeShift k T) D (adjust k T ∘ record k T)
      (change k T) 0 := by
  have hb (s) : observeBody k D s (body k T s) =
      score (testLaw s (adjust k T (record k T s) + (0,(0:Y)))) D := by
    simpa only [add_zero] using offset k D T s 0
  simp only [internalGap,offset,hb,gap,Function.comp_apply,Pi.zero_apply,map_zero]
  exact Finset.abs_expect_le _ _

end

/-! ## The label cost for high products within an arbitrary subset -/

section

variable (k : ℕ)
local notation "N" => dimension k

local notation "im" => HelperEntropy.Image k
local notation "bits" => NativeAux.bits k

variable {G : Type} [AddCommGroup G] [Fintype G]

open NativeHints (upperPart lowerPart exposed expose observeBody body proxy adjust
  record Label reserve internalGap)
local notation "set" => Finset (Fin (dimension k))

def budget (T : set) := 2^(T.card - (bits + 2*k + 2))

def Enough (T : set) : Prop := bits + 2*k + 2 ≤ T.card

theorem reserve_le (T : set) (h : Enough k T) : reserve k ≤ T.card := by
  change bits+k+1 ≤ T.card
  unfold Enough at h
  omega

theorem price (T : set) (h : Enough k T) :
    Fintype.card (Label k T × im) * (4 * budget k T) ≤ 2^(N-2*k) := by
  have ht := T.card_le_univ
  rw [Fintype.card_fin] at ht
  rw [Fintype.card_prod,NativeAux.image_card]
  unfold Label budget
  rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,Finset.card_compl,Fintype.card_fin,
    show 4 = 2^2 from rfl,← pow_add,← pow_add,← pow_add]
  unfold Enough at h
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem all : ∀ᶠ i in atTop, Enough i Finset.univ := by
  filter_upwards [HintWords.projection] with i hi
  simp only [Enough,Finset.card_univ,Fintype.card_fin,dim_formula]
  have hh : (i+1)^4 ≤ (i+1)^5 := Nat.pow_le_pow_right (by omega) (by decide)
  omega

end

/-! ## Security from approximate real rank on the unseen shifts -/

section

local notation "Adv" => fun (i : ℕ) (D : ViewObserver i) ↦
  advantage (native i) (dimension i) (publicSamples i) (fresh i) D

open NativeHints (reserve Label record adjust internalGap)
local notation "SetAt" i:arg => Finset (Fin (dimension i))

theorem original (hl : Hard dimension) (P : Polynomial ℕ)
    (D : ∀ i, ViewObserver i) (hd : Small D P)
    (T : ∀ i, SetAt i) (hT : ∀ᶠ i in atTop, Enough i (T i))
    (η : ℕ → ℝ) (hη : negligible (fun i ↦ ENNReal.ofReal (η i)))
    (ht : ∀ᶠ i in atTop,
      Approx i (includeShift i (T i)) (D i) (budget i (T i)) (η i)) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  rw [NativeHints.iff_internal hl P D hd T (hT.mono fun i hi ↦ reserve_le i _ hi)]
  obtain ⟨ε,hε,he⟩ := uniform hl P
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add hε (negligible_ofReal_add hη hη))
  filter_upwards [he,ht,hT] with i hi ha hn
  apply ENNReal.ofReal_le_ofReal
  refine (internal i (D i) (T i)).trans ?_
  exact hi _ _ (includeShift i (T i)) _ _ _ (hd i) ha (price i (T i) hn)
    (record i (T i)) (adjust i (T i)) (change i (T i)) 0 (zero i _)

theorem by_rank (hl : Hard dimension) (P : Polynomial ℕ)
    (D : ∀ i, ViewObserver i) (hd : Small D P)
    (T : ∀ i, SetAt i) (hT : ∀ᶠ i in atTop, Enough i (T i))
    (hr : ∀ᶠ i in atTop, ∀ X,
      (Matrix.of (localTest i (includeShift i (T i)) (D i) X)).rank ≤ budget i (T i)) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  refine original hl P D hd T hT (fun _ ↦ 0) ?_ (hr.mono fun i hi ↦ exact_rank i _ _ hi)
  simp only [ENNReal.ofReal_zero]
  exact negligible_zero

theorem interactive (hl : Hard dimension) (P : Polynomial ℕ)
    (D : ∀ i, ViewObserver i) (hd : Small D P)
    (T : ∀ i, SetAt i) (hT : ∀ᶠ i in atTop, Enough i (T i))
    (hr : ∀ᶠ i in atTop, ∀ X, ∃ l ≤ budget i (T i),
      Mask.Protocol l (localTest i (includeShift i (T i)) (D i) X)) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  refine by_rank hl P D hd T hT ?_
  filter_upwards [hr] with i hi
  intro X
  obtain ⟨_,hl',hp⟩ := hi X
  exact (NativeProtocol.protocol_rank hp).trans hl'

theorem full_rate (c : ℕ) :
    ∀ᶠ i in atTop, c*(NativeAux.bits i+2*i+2) ≤ dimension i := by
  filter_upwards [HintWords.projection,eventually_ge_atTop c] with i hi hc
  rw [dim_formula]
  have hp : NativeAux.bits i + 2*i + 2 ≤ 2*(i+1)^4 := by omega
  calc
    _ ≤ (i+1) * (2*(i+1)^4) := Nat.mul_le_mul (by omega) hp
    _ = _ := by ring

end

end FormalProof4FHE.LWE.GSWOneCircular.RelativeMask
