import FormalProof4FHE.LWE.GSWOneCircularControlSlotsPhase
import FormalProof4FHE.LWE.GSWOneCircularRequestPairsSecurity

/-! # Security with the cross-pair gadget slots unordered -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ControlSlots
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

open NativePublic (run permute)
open SecretCube (Ready rotated move move_at move_out)
open NativeParity (accept)
open WordSwap (unequal)
open Tangent.Clique.Direct

/-! ## The cost and scores of wiring a fixed exchange -/

section

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe_mark)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
  (Index levelRow signal_product at_level at_public product)
variable (k : ℕ) {b l u : ℕ} {δ : ℝ}
local notation "N" => dimension k
local notation "M" => count k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "offer" => ViewObserver k
local notation "rawTest" D:arg => liftObserver (native k) (dimension k) (publicSamples k) D
local notation "S" => StoredParity.Circuit.wires k
local notation "O" => StoredParity.Circuit.View k
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "readRaw" => unpack (native k) (publicSamples k) (n := N)
local notation "Perm" => Equiv.Perm (Fin (dimension k))
local notation "idealView" => GSWOneCircular.ideal (native k) N pub
local notation "fair" => ($ᵗ (HelperEntropy.Observation k))
local notation "Q" => StoredParity.signal (native k) pub
local notation "Pool" => Fin l × Bool ↪ Fin (dimension k)

noncomputable def wiring (D : offer) (π : Equiv.Perm (Fin M)) : offer :=
  fun X ↦ D (save (permute π (readRaw X)))

theorem wiring_eq (D : offer) (π : Equiv.Perm (Fin M)) :
    rawTest (wiring k D π) = (rawTest D) ∘ permute π := by
  funext X
  simp only [wiring,liftObserver,Function.comp_apply,unpack,readView_storeTranscript]

theorem wiring_size (D : offer) (hd : Mixture S D b) (π : Equiv.Perm (Fin M)) :
    Mixture S (wiring k D π) b := by
  let G := fun X : O ↦ save (permute π (readRaw X))
  have hp : pull G S ⊆ S := by
    rintro _ ⟨_,⟨_,⟨⟨i,j,v⟩,rfl⟩,rfl⟩,rfl⟩
    refine ⟨_,⟨(i,π j,v),rfl⟩,?_⟩
    funext X
    simp only [Function.comp_apply,G,readView_storeTranscript]
    cases i <;> rfl
  obtain ⟨I,hI,μ,F,ha,hb,hc,he⟩ := hd
  refine ⟨I,hI,μ,fun i ↦ F i ∘ G,ha,hb,?_,fun _ ↦ he _⟩
  intro i
  have hg := Builds.series (.wires hp) ((hc i).subst G)
  rw [zero_add,show pull G {F i} = {F i ∘ G} from Set.image_singleton] at hg
  exact hg

theorem raw_twice (L : Pool) (x : Bits l) :
    Function.Involutive (permute (slot k L x) : Obs → Obs) := by
  intro X
  apply Prod.ext
  · exact Matrix.ext fun i j ↦ congrArg (X.1 i) (undo k L x j)
  exact funext fun j ↦ congrArg X.2 (undo k L x j)

theorem wiring_fair (D : offer) (L : Pool) (x : Bits l) :
    score fair (rawTest (wiring k D (slot k L x))) = score idealView D := by
  rw [wiring_eq,ControlRequests.ideal_score,score,score]
  apply congrArg ENNReal.toReal
  apply probOutput_congr rfl
  exact evalDist_bind_bijective_uniform_cross _ (raw_twice k L x).bijective (rawTest D)

theorem real (D : offer) (s : Ks) :
    run (fresh k) s (0,Q s) (rawTest D) = observe k D s s := by
  rw [NativeHints.genuine_body]
  simp only [NativeHints.observeBody,NativeHints.translated,run,score,map_eq_bind_pure_comp,
    Function.comp_def,bind_assoc,LawfulMonad.pure_bind]
  rfl

theorem wiring_real (D : offer) (L : Pool) (s : Ks) (x : Bits l) :
    run (fresh k) (s ∘ exchange L x) (0,phase k L s x)
      (rawTest (wiring k D (slot k L x))) =
      observe k D (s ∘ exchange L x) (s ∘ exchange L x) := by
  let t := s ∘ exchange L x
  let π := slot k L x
  have he : (0,phase k L s x) = permute π ((0,Q t) : Obs) := rfl
  rw [← real,wiring_eq,he]
  have hr : (fun X : Obs ↦ ((rawTest D) ∘ permute π) (X + permute π ((0,Q t) : Obs))) =
      fun X ↦ (rawTest D) (permute π X + (0,Q t)) := by
    funext X
    rw [Function.comp_apply,NativePublic.permute_add,raw_twice k L x (0,Q t)]
  unfold run
  rw [hr]
  exact NativePublic.permute_fixed _ t π (fun X ↦ (rawTest D) (X + (0,Q t)))

end

/-! ## Comparing observers with few different responses to slot exchanges -/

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
local notation "fair" => ($ᵗ (HelperEntropy.Observation k))
local notation "fee" => (1/2:ℝ)^k
local notation "Q" => StoredParity.signal (native k) pub
local notation "Pool" => Fin l × Bool ↪ Fin (dimension k)
local notation "Which" => Fin u ↪ Fin l
local notation "Tickets" => Bits u

open ControlRequests (loss)

/-- Only the number of different acceptance functions after
hardwiring the exchanges is bounded. -/
def Codes (L : Pool) (b : ℕ) (D : offer) :=
  ∃ z : Bits l → Fin b, ∃ r : Fin b → Bits l, ∀ x X,
    accept (rawTest D) (permute (slot k L (r (z x))) X) =
      accept (rawTest D) (permute (slot k L x) X)

theorem align (D : offer) (L : Pool) (s : Ks) (x y : Bits l)
    (h : ∀ X, accept (rawTest D) (permute (slot k L y) X) =
      accept (rawTest D) (permute (slot k L x) X)) :
    run (fresh k) (s ∘ exchange L x) (0,phase k L s x) (rawTest (wiring k D (slot k L y))) =
      observe k D (s ∘ exchange L x) (s ∘ exchange L x) := by
  have he (X : Obs) :
      Pr[= true | (rawTest (wiring k D (slot k L y))) X].toReal =
        Pr[= true | (rawTest (wiring k D (slot k L x))) X].toReal := by
    rw [wiring_eq,wiring_eq]
    exact h X
  rw [← wiring_real]
  simp only [run,score,PartialSearch.event,he]

theorem compare (P : Polynomial ℕ) (hp : RowSwap.Price k u ((queryPoly P).eval k) b δ)
    (D : offer) (hd : Mixture S D (P.eval k)) (L : Pool) (hc : Codes k L b D)
    (s : Ks) (a : Which) (hs : Ready (board L a) s) :
    (𝔼 x, loss k D (rotated (board L a) s x)) ≤ δ := by
  obtain ⟨z,r,hr⟩ := hc
  obtain ⟨C,hC,hv⟩ := chart k L s a hs
  have hx := SecretCube.compare k P hp C (fun x ↦ z (embed a x))
    (fun i ↦ wiring k D (slot k L (r i))) (fun _ ↦ wiring_size k D hd _)
  simp only [hC,hv,wiring_fair] at hx
  refine le_trans (le_of_eq (Finset.expect_congr rfl fun x _ ↦ ?_)) hx
  have he : rotated (board L a) s x = s ∘ exchange L (embed a x) := by
    rw [exchange_embed]
    rfl
  rw [he,align k D L s _ _ (hr (embed a x))]
  rfl

theorem unit_gap {r t : ℝ} (ha : r ∈ Set.Icc (0:ℝ) 1) (hb : t ∈ Set.Icc (0:ℝ) 1) :
    |r-t| ≤ 1 := abs_sub_le_iff.mpr ⟨by linarith [ha.2,hb.1],by linarith [hb.2,ha.1]⟩

theorem prob {α : Type} (χ : ProbComp α) (d : α → ProbComp Bool) :
    score χ d ∈ Set.Icc (0:ℝ) 1 :=
  ⟨ENNReal.toReal_nonneg,ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one⟩

theorem bounded (D : offer) (s : Ks) : loss k D s ≤ 1 := by
  rw [loss,← real]
  have ha := NativeParity.run_range (fresh k) s (0,Q s) (rawTest D)
  exact unit_gap ha (prob idealView D)

theorem finite (P : Polynomial ℕ) (hp : RowSwap.Price k u ((queryPoly P).eval k) b δ)
    (hδ : 0 ≤ δ) (D : offer) (hd : Mixture S D (P.eval k))
    (L : Pool) (hl : 3*(u+k) ≤ l) (hc : Codes k L b D) :
    NativeProtocol.realGap k D ≤ δ + fee := by
  have ht : NativeProtocol.realGap k D ≤ 𝔼 s, loss k D s := by
    unfold NativeProtocol.realGap
    rw [Complement.real_score,← Finset.expect_const
      (Finset.univ_nonempty (α := Ks)) (score idealView D),← Finset.expect_sub_distrib]
    simp only [loss,observe_mark]
    exact Finset.abs_expect_le _ _
  have he (s : Ks) : (𝔼 x : Tickets, loss k D (turn L x s)) ≤
      δ + NativeWord.penalty u (unequal L s) := by
    by_cases h : u ≤ (NativeWord.ones (unequal L s)).card
    · simp only [turn,dite_eq_left h]
      exact le_add_of_le_of_nonneg (compare k P hp D hd L hc s _ (ready L s h))
        (by unfold NativeWord.penalty; positivity)
    have hu := NativeWord.penalty_large _ (show (NativeWord.ones (unequal L s)).card ≤ u
      from le_of_not_ge h)
    exact Finset.expect_le Finset.univ_nonempty fun x _ ↦
      (bounded k D _).trans (le_add_of_nonneg_of_le hδ hu)
  rw [randomize u L] at ht
  refine ht.trans ((Finset.expect_le_expect fun s _ ↦ he s).trans ?_)
  rw [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty,
    WordSwap.fair L (NativeWord.penalty u)]
  exact add_le_add le_rfl (NativeWord.penalty_le hl)

end

/-! ## Exactly which ordering information is withheld -/

section

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe_mark)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
  (Index levelRow signal_product at_level at_public product)
variable (k : ℕ) {b l u : ℕ} {δ : ℝ}
local notation "N" => dimension k
local notation "M" => count k
local notation "Obs" => HelperEntropy.Observation k
local notation "offer" => ViewObserver k
local notation "rawTest" D:arg => liftObserver (native k) (dimension k) (publicSamples k) D
local notation "Pool" => Fin l × Bool ↪ Fin (dimension k)

theorem combine (L : Pool) (x y : Bits l) (v : Fin (N+1)) :
    flags L (Parity.combine x y) v =
      Parity.combine (flags L x v) (flags L y v) := by
  funext i
  simp only [flags,Parity.combine]
  split <;> rfl

theorem together (L : Pool) (x y : Bits l) (j : Fin M) :
    slot k L x (slot k L y j) = slot k L (Parity.combine x y) j := by
  apply NativeOracle.columns k _ _ _ j
  · intro i
    simp only [slot_public]
  intro i d
  simp only [level,combine k L x y]
  exact congrArg (fun t ↦ levelRow k (t,i.2) d)
    (SecretCube.move_mul _ (flags L x i.2) (flags L y i.2) i.1)

theorem neutral (L : Pool) (j : Fin M) :
    slot k L (fun _ ↦ false) j = j := by
  apply NativeOracle.columns k _ _ _ j
  · exact slot_public k L _
  intro i d
  have he : flags L (fun _ ↦ false) i.2 = fun _ ↦ false := by
    funext a
    simp [flags]
  rw [level,he,exchange_none]

noncomputable def act (L : Pool) (x : Bits l) (X : Obs) : Obs :=
  permute (slot k L x) X

theorem mul (L : Pool) (x y : Bits l) (X : Obs) :
    act k L y (act k L x X) = act k L (Parity.combine x y) X := by
  apply Prod.ext
  · exact Matrix.ext fun i j ↦ congrArg (X.1 i) (together k L x y j)
  exact funext fun j ↦ congrArg X.2 (together k L x y j)

theorem zero (L : Pool) (X : Obs) : act k L (fun _ ↦ false) X = X := by
  apply Prod.ext
  · exact Matrix.ext fun i j ↦ congrArg (X.1 i) (neutral k L j)
  exact funext fun j ↦ congrArg X.2 (neutral k L j)

/-- The observer gets the full input up to one common swap per pair,
restricted to control slots at targets in other pairs. -/
noncomputable def release (L : Pool) (X : Obs) : Set Obs := Set.range (fun x ↦ act k L x X)

theorem mem (L : Pool) (X : Obs) : X ∈ release k L X := ⟨_,zero k L X⟩

theorem act_release (L : Pool) (X : Obs) (x : Bits l) :
    release k L (act k L x X) = release k L X := by
  ext Y
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨_,(mul k L x y X).symm⟩
  rintro ⟨y,rfl⟩
  refine ⟨Parity.combine x y,?_⟩
  have he : Parity.combine x (Parity.combine x y) = y := by
    funext j
    simp [Parity.combine]
  simp only [mul,he]

theorem complete (L : Pool) (X Y : Obs) :
    release k L X = release k L Y ↔ ∃ x, act k L x X = Y := by
  constructor
  · intro h
    exact (h.symm ▸ mem k L Y : Y ∈ release k L X)
  rintro ⟨x,rfl⟩
  exact (act_release k L X x).symm

theorem invariant (L : Pool) (D : offer)
    (h : ∀ X Y, release k L X = release k L Y → accept (rawTest D) X = accept (rawTest D) Y) :
    Codes k L 1 D := by
  refine ⟨fun _ ↦ 0,fun _ _ ↦ false,fun x X ↦ h _ _ ?_⟩
  exact (act_release k L X _).trans (act_release k L X x).symm

end

/-! ## Hiding only the cross-pair ordering of slots of the stored key -/

section

open PrecisionGates (twoWidths twoWidths_fits)
open Operational (Reusable)
open Tangent.Clique.Direct.MaskCell.Block.Dimension (raise_dimension)
local notation "ListAt" i:arg l:arg => Fin l × Bool ↪ Fin (dimension i)

theorem uniform (d : ℕ → ℕ) (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
    (P J : Polynomial ℕ) (D : ∀ i, ViewObserver i) (he : Small D P)
    (hc : ∀ᶠ i in atTop, ∃ l, ∃ L : ListAt i l,
      3*(d (atRoot i)+i) ≤ l ∧ Codes i L (J.eval i) (D i)) :
    negligible (fun i ↦ ENNReal.ofReal (NativeProtocol.realGap i (D i))) := by
  obtain ⟨ε,hε,h⟩ := RowSwap.price d hd hl (queryPoly P) J
  refine negligible_of_eventuallyLE ?_
    (negligible_ofReal_add hε DiscreteGaussianTail.half_pow_negligible)
  filter_upwards [h,hc] with i hi hh
  obtain ⟨l,L,hL,hr⟩ := hh
  exact ENNReal.ofReal_le_ofReal (finite i P hi.2 hi.1 (D i) (he i) L hL hr)

theorem original (d : ℕ → ℕ) (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
    (P J : Polynomial ℕ) (D : ∀ i, ViewObserver i) (he : Small D P)
    (hc : ∀ᶠ i in atTop, ∃ l, ∃ L : ListAt i l,
      3*(d (atRoot i)+i) ≤ l ∧ Codes i L (J.eval i) (D i)) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) := by
  refine negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal (NativeProtocol.original_gap i _))
    (negligible_ofReal_add (uniform d hd hl P J D he hc)
      (NativeFlip.zero_to_ideal (raise_dimension hd hl) P D he))

theorem available : ∀ᶠ i in atTop, Nonempty (ListAt i (55*i/2)) := by
  filter_upwards [eventually_ge_atTop 54] with i hi
  have hi' : 55*i ≤ (i+1)^5 := by
    calc
      _ ≤ (i+1)*(i+1) := Nat.mul_le_mul (by omega) (by omega)
      _ ≤ _ := by rw [← sq]; exact Nat.pow_le_pow_right (by omega) (by decide)
  apply Function.Embedding.nonempty_of_card_le
  simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,dim_formula]
  omega

theorem linear_family (hl : Hard twoWidths)
    (P J : Polynomial ℕ) (D : ∀ i, ViewObserver i) (he : Small D P)
    (hc : ∀ᶠ i in atTop, ∃ L : ListAt i (55*i/2), Codes i L (J.eval i) (D i)) :
    Reusable fresh ∧ negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) := by
  refine ⟨(PrecisionGates.twoWidths_family hl).1,original twoWidths twoWidths_fits hl P J D he ?_⟩
  filter_upwards [hc,RequestPairs.linear_bound] with i hi ht
  obtain ⟨L,hL⟩ := hi
  exact ⟨_,L,by omega,hL⟩

theorem projected (hl : Hard twoWidths)
    (P : Polynomial ℕ) (D : ∀ i, ViewObserver i) (he : Small D P)
    (hc : ∀ᶠ i in atTop, ∃ L : ListAt i (55*i/2),
      ∀ X Y, release i L X = release i L Y →
        accept (liftObserver (native i) (dimension i) (publicSamples i) (D i)) X =
        accept (liftObserver (native i) (dimension i) (publicSamples i) (D i)) Y) :
    Reusable fresh ∧ negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) := by
  apply linear_family hl P 1 D he
  filter_upwards [hc] with i hi
  obtain ⟨L,hL⟩ := hi
  exact ⟨L,by rw [Polynomial.eval_one]; exact invariant i L _ hL⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.ControlSlots
