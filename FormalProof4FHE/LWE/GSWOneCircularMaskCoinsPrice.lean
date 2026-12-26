import FormalProof4FHE.LWE.GSWOneCircularMaskCoinsLinear

/-! # Binary LWE comparison for the shifted mask distribution -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.MaskCoins
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe)
open Extrapolate (score)
open Mini.Remix (atRoot smaller)
open NativeBias (uniform_average iid_average)
open LeftoverHash (binarySubsetSum)
open TFHE.NoiseBounds
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)

open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary

open NativePublic (run)
open NativeParity (accept)
open Tangent.Clique.Direct
open ControlSlots (Single slopes affine)

/-! ## A short label on the random mask bits -/

section

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe_mark)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
  (Index levelRow signal_product at_level at_public product)
variable (k : ℕ) {b l u : ℕ} {δ : ℝ}
local notation "N" => dimension k
local notation "M" => count k
local notation "Ks" => Bits (dimension k)
local notation "W" => width k
local notation "q" => modulus k
local notation "fair" => ($ᵗ (HelperEntropy.Observation k))
local notation "fee" => (1/2:ℝ)^k
local notation "Body" => Affine.Body k
local notation "Pool" => Fin l ↪ Fin (dimension k)
local notation "Which" => Fin u ↪ Fin l
local notation "Tickets" => Bits u

local notation "Test" => HelperEntropy.Observation k → ProbComp Bool
local notation "Coins" => Bits l

local notation "delta" => Bits (dimension k) → Bits l → Affine.Body k
local notation "tryAt" => Bits (dimension k) → Bits l → HelperEntropy.Observation k → ProbComp Bool
local notation "family" => Fin b → HelperEntropy.Observation k → ProbComp Bool

def Cost (L : Pool) (u r : ℕ) (T : Test) : Prop :=
  ∀ C : SecretCube.Chart N M u q, Set.range C.slots ⊆ Set.range L →
    ∀ A, Mixture (batch q u M W) (SecretCube.test C A T) r

noncomputable def pay (L : Pool) (V : delta) (T : tryAt) (s : Ks) (r : Coins) :=
  |run (fresh k) s (0,phase k L s r + V s r) (T s r) - score fair (T s r)|

def Eligible (L : Pool) (u b p : ℕ) (V : delta) (T : tryAt) : Prop :=
  ∀ (y : Coins) (s : Ks) (a : Fin u ↪ Fin l), (∀ i, y (a i) = true) →
    let t := assign (a.trans L) s
    (∀ j, Single (fun x ↦ V (t x) (coins L y (t x)) j)) ∧
      ∃ F : Fin b → Test, ∃ z : Bits u → Fin b, (∀ i, Cost k L u p (F i)) ∧
        ∀ x, T (t x) (coins L y (t x)) = F (z x)

theorem compare {p : ℕ} (hp : RowSwap.Price k u p b δ)
    (L : Pool) (C : SecretCube.Chart N M u q) (hc : Set.range C.slots ⊆ Set.range L)
    (F : family) (z : Tickets → Fin b) (hf : ∀ i, Cost k L u p (F i)) :
    (𝔼 x, |run (fresh k) (C.key x) (0,C.shift x) (F (z x)) -
      score fair (F (z x))|) ≤ δ := by
  have ha := Finset.expect_le Finset.univ_nonempty fun A _ ↦
    hp z (fun i ↦ SecretCube.test C A (F i)) (fun i ↦ hf i C hc A)
  rw [Finset.expect_comm] at ha
  refine le_trans (Finset.expect_le_expect ?_) ha
  intro x _
  rw [← SecretCube.matched C (fresh k) x,← SecretCube.independent C,← Finset.expect_sub_distrib]
  exact Finset.abs_expect_le _ _

theorem augment (C : SecretCube.Chart N M u q)
    (v : Tickets → Body) (hv : ∀ j, Single (fun x ↦ v x j)) :
    ∃ C' : SecretCube.Chart N M u q, C'.key = C.key ∧ C'.slots = C.slots ∧
      C'.shift = fun x ↦ C.shift x + v x := by
  refine ⟨{ C with
    shift := fun x ↦ C.shift x + v x
    center := fun A ↦ C.center A + v (fun _ ↦ false)
    translate := fun A ↦ C.translate A + slopes v
    law := ?_ },rfl,rfl,rfl⟩
  intro A x
  rw [← add_assoc,C.law,affine v hv x,vecMul_add]
  abel

theorem conditional {p : ℕ} (hp : RowSwap.Price k u p b δ)
    (L : Pool) (V : delta) (T : tryAt) (ht : Eligible k L u b p V T)
    (y : Coins) (s : Ks) (a : Which) (ha : ∀ i, y (a i) = true) :
    (𝔼 x, pay k L V T (assign (a.trans L) s x)
      (coins L y (assign (a.trans L) s x))) ≤ δ := by
  obtain ⟨hv,F,z,hf,hz⟩ := ht y s a ha
  obtain ⟨C,he,hs,hc⟩ := chart k L y s a ha
  obtain ⟨C',hk,hr,hv'⟩ := augment k C _ hv
  have hr' : Set.range C'.slots ⊆ Set.range L := by
    rw [hr,hs]
    rintro _ ⟨i,rfl⟩
    exact ⟨a i,rfl⟩
  have hh := compare k hp L C' hr' F z hf
  simp only [hk,hv',hc,he,Function.comp_apply] at hh
  simp only [pay,hz]
  exact hh

theorem finite {p : ℕ} (hp : RowSwap.Price k u p b δ) (hδ : 0 ≤ δ)
    (L : Pool) (hl : 3*(u+k) ≤ l) (V : delta) (T : tryAt) (ht : Eligible k L u b p V T) :
    (𝔼 s, 𝔼 r, pay k L V T s r) ≤ δ + fee := by
  have he (y : Coins) :
      (𝔼 s, pay k L V T s (coins L y s)) ≤ δ + NativeWord.penalty u y := by
    by_cases h : u ≤ (NativeWord.ones y).card
    · obtain ⟨a,ha⟩ := NativeWord.select y h
      rw [← assign_uniform (a.trans L)]
      refine le_add_of_le_of_nonneg ?_ (by unfold NativeWord.penalty; positivity)
      exact Finset.expect_le Finset.univ_nonempty fun s _ ↦ conditional k hp L V T ht y s a ha
    have hu := NativeWord.penalty_large _ (show (NativeWord.ones y).card ≤ u from le_of_not_ge h)
    refine Finset.expect_le Finset.univ_nonempty fun s _ ↦
      le_trans ?_ (le_add_of_nonneg_of_le hδ hu)
    exact ControlSlots.unit_gap (NativeParity.run_range _ _ _ _) (ControlSlots.prob _ _)
  rw [coins_uniform L (pay k L V T)]
  refine (Finset.expect_le_expect fun y _ ↦ he y).trans ?_
  rw [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty]
  exact add_le_add le_rfl (NativeWord.penalty_le hl)

end

/-! ## The whole key with one synchronized random bit per selected owner -/

section

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe_mark)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
  (Index levelRow signal_product at_level at_public product)
variable (k : ℕ) {b l u : ℕ} {δ : ℝ}
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "offer" => ViewObserver k
local notation "rawTest" D:arg => liftObserver (native k) (dimension k) (publicSamples k) D
local notation "S" => StoredParity.Circuit.wires k
local notation "pub" => publicSamples k
local notation "idealView" => GSWOneCircular.ideal (native k) N pub
local notation "fee" => (1/2:ℝ)^k
local notation "Body" => Affine.Body k
local notation "Q" => StoredParity.signal (native k) pub
local notation "Pool" => Fin l ↪ Fin (dimension k)

local notation "Mask" => PlantedMasks.Mask k
local notation "Test" => HelperEntropy.Observation k → ProbComp Bool
local notation "Coins" => Bits l

theorem translate (s : Ks) (A : Mask) (v : Body) (F : Test) :
    run (fresh k) s (A,v) F =
      run (fresh k) s (0,v - binaryEmbed s ᵥ* A) F := by
  have he (B : Mask) (z : Body) : (B,binaryEmbed s ᵥ* B + z) + ((A,v) : Obs) =
      (B+A,binaryEmbed s ᵥ* (B+A) + z) + ((0,v - binaryEmbed s ᵥ* A) : Obs) := by
    simp only [Prod.mk_add_mk,add_zero,vecMul_add]
    exact Prod.ext rfl (by dsimp; abel)
  simp only [run,score,Tangent.Twin.fixed,bind_assoc,LawfulMonad.pure_bind,PartialSearch.event,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card,he]
  exact Fintype.expect_equiv (Equiv.addRight A) _ _ fun _ ↦ rfl

/-- The label may even be chosen with knowledge of the entire
secret and all the added bits. -/
noncomputable def mean (L : Pool) (z : Ks → Coins → Fin b) (D : Fin b → offer) :=
  𝔼 s, 𝔼 r, |run (fresh k) s (stamp k L r,Q s) (rawTest (D (z s r))) -
    score idealView (D (z s r))|

theorem base (P : Polynomial ℕ) (D : Fin b → offer) (hd : ∀ i, Mixture S (D i) (P.eval k))
    (L : Pool) (z : Ks → Coins → Fin b) :
    Eligible k L u b ((queryPoly P).eval k) (fun _ _ ↦ 0)
      (fun s r ↦ rawTest (D (z s r))) := by
  intro y s a _
  let t := assign (a.trans L) s
  refine ⟨fun _ ↦ Or.inl fun _ _ ↦ rfl,fun i ↦ rawTest (D i),
    fun x ↦ z (t x) (coins L y (t x)),?_,fun _ ↦ rfl⟩
  exact fun i C _ A ↦ SecretCube.compile k P (D i) (hd i) C A

theorem random (P : Polynomial ℕ) (hp : RowSwap.Price k u ((queryPoly P).eval k) b δ)
    (hδ : 0 ≤ δ) (L : Pool) (hl : 3*(u+k) ≤ l) (z : Ks → Coins → Fin b)
    (D : Fin b → offer) (hd : ∀ i, Mixture S (D i) (P.eval k)) :
    mean k L z D ≤ δ + fee := by
  have hf := finite k hp hδ L hl _ _ (base k P D hd L z)
  simpa only [mean,translate k _ (stamp k L _),ControlRequests.ideal_score,pay,phase,add_zero]
    using hf

end

end FormalProof4FHE.LWE.GSWOneCircular.MaskCoins
