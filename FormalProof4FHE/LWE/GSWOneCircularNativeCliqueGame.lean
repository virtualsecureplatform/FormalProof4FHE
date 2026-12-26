import FormalProof4FHE.LWE.GSWOneCircularNativeCliqueCancellation

/-! # Comparing the original game with a translation of genuine responses -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeClique
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)

open NativeHints (observeBody reserve record restore)
open NativeXor (Fits val bit)
open GSWBinaryRandomization (Monomial monomialValue)
open Parity (combine flipBy)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank levelRow)
open GSWQuadraticPreimageGSW

/-! ## The independent translation acts on the whole stored key -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Mask" => PlantedMasks.Mask k
local notation "Body" => Correction.Affine.Body k
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "Q" => StoredParity.signal (native k) pub

variable (T : Finset (Fin (dimension k)))

local notation "S" => StoredParity.Circuit.wires k
local notation "idealView" => GSWOneCircular.ideal (native k) N pub

variable (U : Finset (Fin (dimension k))) (w : Bits (dimension k))

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe_mark observe_blank)
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)
open Tangent.Clique.Direct.Complement (real_score zero_score)
local notation "realView" => GSWOneCircular.real (native k) N pub (fresh k)
local notation "zeroView" => GSWOneCircular.zero (native k) N pub (fresh k)
local notation "adv" f:arg => advantage (native k) N pub (fresh k) f

noncomputable def outcome (f : ViewObserver k) (z : Body) :=
  𝔼 s, observeBody k f s (Q s + z)

theorem real_eq (f : ViewObserver k) : score realView f = outcome k f 0 := by
  rw [real_score,outcome]
  simp only [add_zero,← NativeHints.genuine_body,observe_mark]

def moved (f : ViewObserver k) (z : Body) := NativeShift.shifted k f (0,z)

theorem moved_save (f : ViewObserver k) (z : Body) (A : Mask) (b : Body) :
    moved k f z (save (A,b)) = f (save (A,b+z)) := by
  simp only [moved,NativeShift.shifted,unpack,readView_storeTranscript,Prod.mk_add_mk,add_zero]

theorem gates (P : Polynomial ℕ) (f : ViewObserver k) (hf : Mixture S f (P.eval k))
    (z : Body) : Mixture S (moved k f z) ((queryPoly P).eval k) :=
  NativeShift.shifted_gates k P f hf _

theorem compose (f : ViewObserver k) (z y : Body) :
    outcome k (moved k f z) y = outcome k f (y+z) := by
  unfold outcome
  refine Finset.expect_congr rfl fun s _ ↦ ?_
  simp only [NativeRedact.score_eq,NativeHints.response,moved_save,← add_assoc,
    add_right_comm _ z]

theorem applied (f : ViewObserver k) (z : Body) :
    score realView (moved k f z) = outcome k f z := by
  rw [real_eq,compose,zero_add]

noncomputable def gap (f : ViewObserver k) :=
  |outcome k f 0 - 𝔼 t, outcome k f (correction k U t)|

theorem randomized (f : ViewObserver k) :
    |(𝔼 t, outcome k f (correction k U t)) - score idealView f| ≤ average k U f := by
  have h : (𝔼 _ : Ks, 𝔼 _ : Ks, score idealView f) = score idealView f := by
    simp only [Finset.expect_const Finset.univ_nonempty]
  unfold outcome
  conv_lhs => arg 1; rhs; rw [← h]
  rw [← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect fun t _ ↦ ?_)
  rw [← Finset.expect_sub_distrib]
  exact Finset.abs_expect_le _ _

theorem difference (f : ViewObserver k) :
    |adv f - gap k U f| ≤ |score zeroView f - score idealView f| + average k U f := by
  change abs (|score realView f - score zeroView f| - gap k U f) ≤ _
  rw [real_eq,gap]
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [sub_sub_sub_cancel_left,add_comm,abs_sub_comm (score zeroView f)]
  exact (abs_sub_le _ _ _).trans (add_le_add (randomized k U f) le_rfl)

theorem agrees (hl : Hard dimension) (P : Polynomial ℕ) (f : ∀ i, ViewObserver i)
    (hf : Small f P) (V : ∀ i, Finset (Fin (dimension i)))
    (hV : ∀ᶠ i in atTop, 2 * reserve i ≤ (V i).card) :
    negligible (fun i ↦ ENNReal.ofReal |advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (f i) - gap i (V i) (f i)|) := by
  obtain ⟨ε,hε,ht⟩ := security hl P
  refine negligible_of_eventuallyLE ?_
    (negligible_ofReal_add (NativeFlip.zero_to_ideal hl P f hf) hε)
  filter_upwards [ht,hV] with i hi hv
  exact ENNReal.ofReal_le_ofReal ((difference i _ _).trans
    (add_le_add le_rfl (hi _ hv _ (hf i))))

theorem circular_iff (hl : Hard dimension) (V : ∀ i, Finset (Fin (dimension i)))
    (hV : ∀ᶠ i in atTop, 2 * reserve i ≤ (V i).card) :
    Circular ↔ ∀ (P : Polynomial ℕ) (f : ∀ i, ViewObserver i), Small f P →
      negligible (fun i ↦ ENNReal.ofReal (gap i (V i) (f i))) := by
  constructor
  · intro h P f hf
    refine negligible_of_le ?_ (negligible_ofReal_add (h P f hf) (agrees hl P f hf V hV))
    intro i
    apply ENNReal.ofReal_le_ofReal
    linarith only [neg_le_abs (advantage (native i) (dimension i) (publicSamples i)
      (fresh i) (f i) - gap i (V i) (f i))]
  intro h P f hf
  refine negligible_of_le ?_ (negligible_ofReal_add (h P f hf) (agrees hl P f hf V hV))
  intro i
  apply ENNReal.ofReal_le_ofReal
  linarith only [le_abs_self (advantage (native i) (dimension i) (publicSamples i)
    (fresh i) (f i) - gap i (V i) (f i))]

end

/-! ## Decomposing the independent translation into single unordered pairs -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "R" => ZMod (modulus k)
local notation "Ks" => Bits (dimension k)
local notation "Body" => Correction.Affine.Body k

variable (T : Finset (Fin (dimension k)))

local notation "Pos" => Fin (dimension k)
local notation "gwt" => GSWMixedStoredView.weight (native k) N (publicSamples k)
local notation "gshape" => shape (native k) N (publicSamples k)

variable (U : Finset (Fin (dimension k))) (w : Bits (dimension k))

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe_mark observe_blank)
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)
open Tangent.Clique.Direct.Complement (real_score zero_score)

local notation "Pair" => Fin (dimension k) × Fin (dimension k)

def pairAt (m : Monomial N) : Option Pair :=
  match m with
  | .quadratic i j => if i = j then none else some (min i j,max i j)
  | _ => none

def increment (p : Pair) : Body := fun c ↦
  if pairAt k (gshape c) = some p then -(gwt c) else 0

def active (t : Ks) : Finset Pair :=
  (U ×ˢ U).filter fun p ↦ p.1 < p.2 ∧ t p.1 = true ∧ t p.2 = true

theorem mem_active (t : Ks) (i j : Pos) :
    (i,j) ∈ active k U t ↔ i ∈ U ∧ j ∈ U ∧ i < j ∧ t i = true ∧ t j = true := by
  simp [active,and_assoc]

theorem single (t : Ks) (m : Monomial N) (a : R) :
    (if selected k U t m then -a else 0) =
      ∑ p ∈ active k U t, if pairAt k m = some p then -a else 0 := by
  cases m with
  | zero | linear => simp [selected,pairAt]
  | quadratic i j =>
    rcases lt_trichotomy i j with h|h|h
    · simp [selected,pairAt,h.ne,min_eq_left h.le,max_eq_right h.le,Finset.sum_ite_eq,
        mem_active,h]
    · subst j
      simp [selected,pairAt]
    simp [selected,pairAt,h.ne',min_eq_right h.le,max_eq_left h.le,Finset.sum_ite_eq,
      mem_active,h,and_comm,and_left_comm,and_assoc]

theorem expansion (t : Ks) :
    correction k U t = ∑ p ∈ active k U t, increment k p := by
  funext c
  rw [Finset.sum_apply]
  exact single k U t (gshape c) (gwt c)

theorem path (f : ViewObserver k) (Z : Finset Pair) {ε : ℝ}
    (h : ∀ (p : Pair) (z : Body), |outcome k f z - outcome k f (z + increment k p)| ≤ ε) :
    |outcome k f 0 - outcome k f (∑ p ∈ Z, increment k p)| ≤ (Z.card:ℝ)*ε := by
  induction Z using Finset.induction_on with
  | empty => simp
  | @insert p Z hp ih =>
    rw [Finset.sum_insert hp,Finset.card_insert_of_notMem hp,Nat.cast_add,Nat.cast_one,
      add_mul,one_mul,add_comm (increment k p)]
    exact (abs_sub_le _ _ _).trans (add_le_add ih (h _ _))

theorem finite (f : ViewObserver k) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ (p : Pair) (z : Body), |outcome k f z - outcome k f (z + increment k p)| ≤ ε) :
    gap k U f ≤ (U.card:ℝ)^2 * ε := by
  unfold gap
  conv_lhs => arg 1; lhs; rw [← Finset.expect_const
    (s := Finset.univ (α := Ks)) Finset.univ_nonempty (outcome k f 0)]
  rw [← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun t _ ↦ ?_)
  rw [expansion]
  refine (path k f _ h).trans (mul_le_mul_of_nonneg_right ?_ hε)
  have hn : (active k U t).card ≤ U.card^2 := by
    rw [sq,← Finset.card_product]
    exact Finset.card_filter_le _ _
  exact_mod_cast hn

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeClique
