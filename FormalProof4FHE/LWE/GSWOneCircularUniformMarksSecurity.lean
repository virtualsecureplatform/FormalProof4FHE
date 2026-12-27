import FormalProof4FHE.LWE.GSWOneCircularUniformMarksPermutation

/-! # A comparison on a uniform set with protected pairs -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.UniformMarks

open GSWSelfKey Prediction GSWSampling Security GSWStoredSecurityView
open GSWQuadraticPreimageParameters RecursiveQuadraticParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open Extrapolate (score)
open Tangent.Clique.Direct.Flip.Original (size size_eq)

open NativeHints (observeBody translated)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open TFHE.NoiseBounds

open StoredParity.Circuit (Circular)
open NativeHints (genuine_body advantage_eq as_message)
open GSWQuadraticPreimage (splitEquiv)
open GSWMixedStoredView
open JointCompression (joint privateAt)
open NativeHints (record adjust body upperPart relevant address Label)
open BoundedMoment
open JointCompression (Close)
open PairBalance (test)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (smaller square_bound)
open NativeHints (penalty)

open NativeDiagonal (probe)
open DigitSlice (layer avg)
open RowColumn (panel rate branch compressed)
open FreshEntropy (atStep before)
open LocalReserve (average total triangle convex selection)

open FreshSphere (flip flip_eq sphere)
open CountTails (balance loss hits radix exponent bits)
open InsideKey (restrict assemble)
open ProjectionTest (Near Private Energy label pooled)

open SparseClique (few supports center encode identity changeGap shift translate)
open HiddenPositions (Choices Enough risk reachNear reachFar)
open PrecisionGates (twoWidths twoWidths_fits)
open FreshSphere (order)

open BlockChoice (countAt cells hint support secret Draw)
open MarkedCells (capacity covers picked hit Pairs)
open SparseFlip (indicator)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
  (levelRow gadgetBlock signal_product)
open SparseClique (slope direction cross)

open NativeMarks (gap testGap change select)
open MarkMatching (threshold)

/-! ## Distribution of the changed key at fixed secret and support -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "Y" => StoredParity.Circuit.Correction.Affine.Body k
local notation "Pos" => Fin (dimension k)
local notation "obs" => HelperEntropy.Observation k

local notation "set" => Finset (Fin (dimension k))

local notation "Graph" => Pairs (dimension k)
local notation "opts" t:arg => Bits (dimension k) × MarkedCells.Menu k (dimension k) × t
local notation "draw" => HiddenPositions.key k
local notation "info" i:arg t:arg => Bits (dimension i) × MarkedCells.Menu i (dimension i) × t
local notation "Yt" i:arg => StoredParity.Circuit.Correction.Affine.Body i

theorem exchange (r : ℕ) (f : Ks → (set) → ℝ) :
    (𝔼 s, 𝔼 U ∈ supports N r, f s U) =
    𝔼 t, 𝔼 U ∈ supports N r, f (FreshSphere.flip t U) U := by
  rw [Finset.expect_comm]
  conv_rhs => rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun U _ ↦ ?_
  symm
  exact Fintype.expect_equiv (Function.Involutive.toPerm (fun t : Ks ↦ FreshSphere.flip t U)
    (fun t ↦ HiddenPositions.undo t U)) _ _ (fun _ ↦ rfl)

variable {J : Type}

noncomputable def discrepancy (G : Ks → Graph) (u : Ks → (set) → J)
    (D : opts J → offer) (z : opts J → Y) (Z : opts J → obs) (s : Ks) (U : set) :=
  let t := FreshSphere.flip s U
  let a := (t,NativeMarks.select k U (G t),u s U)
  gap k s U (G t) (D a) (z a) (Z a)

noncomputable def error (r : ℕ) (G : Ks → Graph) (u : Ks → (set) → J)
    (D : opts J → offer) (z : opts J → Y) (Z : opts J → obs) :=
  𝔼 s, 𝔼 U ∈ supports N r, discrepancy k G u D z Z s U

theorem layout {r b : ℕ} [NeZero b] (e : Fin r × Fin b ↪ Pos)
    (G : Ks → Graph) (u : Ks → (set) → J)
    (D : opts J → offer) (z : opts J → Y) (Z : opts J → obs) :
    error k r G u D z Z =
      𝔼 σ : Equiv.Perm Pos,
        let a := e.trans σ.toEmbedding
        testGap k a G (fun p ↦ u (draw (support a) p) (support a p.2)) D z Z := by
  rw [error,exchange]
  simp_rw [symmetrize (e := e)]
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun σ _ ↦ ?_
  rw [testGap,← Finset.univ_product_univ,Finset.expect_product]
  simp only [discrepancy,HiddenPositions.undo]
  rfl

theorem all (l : ℕ) (hl : 1 ≤ l) (ht : l ≤ 4) (h : Hard twoWidths) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (A : Type) [Fintype A]
        (G : Bits (dimension i) → Pairs (dimension i))
        (u : Bits (dimension i) → Finset (Fin (dimension i)) → A)
        (D : info i A → ViewObserver i) (z : info i A → Yt i)
        (Z : info i A → HelperEntropy.Observation i),
        Fintype.card A ≤ 2^MarkedCells.extra i →
        (∀ a, Mixture (StoredParity.Circuit.wires i) (D a) (P.eval i)) →
        (∀ t, 6*(G t).card ≤ MarkMatching.threshold i * cells i l ^ 2) →
        error i (countAt i l) G u D z Z ≤ ε i := by
  obtain ⟨ε,he,hε⟩ := NativeMarks.security l hl h P
  refine ⟨ε,he,?_⟩
  filter_upwards [hε,eventually_ge_atTop 2] with i hi hk
  intro A _ G u D z Z hc hD hG
  have : NeZero (cells i l) := ⟨by unfold cells; positivity⟩
  rw [layout i (BlockChoice.place (BlockChoice.fits i l hk hl ht))]
  exact Finset.expect_le Finset.univ_nonempty fun _ _ ↦ hi A _ G _ D z Z hc hD hG

end

/-! ## The real-to-changed comparison on uniform hidden supports -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "Pub" => publicSamples k
local notation "sig" => StoredParity.signal (native k) (publicSamples k)
local notation "fix" => observe k
local notation "adj" => observeBody k
local notation "adv" => advantage (native k) (dimension k) (publicSamples k) (fresh k)

local notation "set" => Finset (Fin (dimension k))

local notation "Graph" => Pairs (dimension k)

noncomputable def changed (G : Ks → Graph) (D : offer) (s : Ks) (U : set) :=
  adj D s (sig s - change k (G (FreshSphere.flip s U)) s U)

noncomputable def toZero (r : ℕ) (G : Ks → Graph) (D : offer) :=
  𝔼 s, 𝔼 U ∈ supports N r, |changed k G D s U - fix D s (blank k)|

noncomputable def movement (r : ℕ) (G : Ks → Graph) (D : offer) :=
  |𝔼 s, (fix D s s - 𝔼 U ∈ supports N r, changed k G D s U)|

theorem constant (r : ℕ) (G : Ks → Graph) (D : offer) :
    toZero k r G D = error k r G (fun _ _ ↦ ()) (fun _ ↦ D) (fun _ ↦ 0)
      (fun _ ↦ stamp (native k) Pub (blank k)) := by
  simp only [toZero,error,discrepancy,gap,changed,add_zero,as_message]

theorem close (r : ℕ) (hr : r ≤ N) (G : Ks → Graph) (D : offer) :
    |adv D - movement k r G D| ≤ toZero k r G D := by
  rw [advantage_eq,movement,toZero]
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect ?_)
  intro s _
  have hs : (supports N r).Nonempty :=
    Finset.card_pos.mp (by rw [SparseClique.size]; exact Nat.choose_pos hr)
  rw [sub_sub_sub_cancel_left]
  conv_lhs => arg 1; rhs; rw [← Finset.expect_const hs (fix D s (blank k))]
  rw [← Finset.expect_sub_distrib]
  exact Finset.abs_expect_le _ _

theorem uniform (l : ℕ) (hl : 1 ≤ l) (ht : l ≤ 4) (h : Hard twoWidths) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (G : Bits (dimension i) → Pairs (dimension i)) (D : ViewObserver i),
        Mixture (StoredParity.Circuit.wires i) D (P.eval i) →
        (∀ t, 6*(G t).card ≤ MarkMatching.threshold i * cells i l ^ 2) →
        toZero i (countAt i l) G D ≤ ε i := by
  obtain ⟨ε,he,hε⟩ := all l hl ht h P
  refine ⟨ε,he,?_⟩
  filter_upwards [hε] with i hi
  intro G D hD hG
  rw [constant]
  exact hi Unit G _ _ _ _ (by rw [Fintype.card_unit]; exact Nat.one_le_two_pow)
    (fun _ ↦ hD) hG

theorem circular_iff (l : ℕ) (hl : 1 ≤ l) (ht : l ≤ 4) (hh : Hard twoWidths)
    (G : ∀ i, Bits (dimension i) → Pairs (dimension i))
    (hG : ∀ᶠ i in atTop, ∀ t, 6*(G i t).card ≤ MarkMatching.threshold i * cells i l ^ 2) :
    Circular ↔ ∀ (P : Polynomial ℕ) (D : ∀ i, ViewObserver i), Small D P →
      negligible (fun i ↦ ENNReal.ofReal (movement i (countAt i l) (G i) (D i))) := by
  constructor <;> intro h P D hD
  all_goals
    obtain ⟨ε,he,hh'⟩ := uniform l hl ht hh P
    refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add (h P D hD) he)
    filter_upwards [hh',hG,eventually_ge_atTop 2] with i hi hg hk
    apply ENNReal.ofReal_le_ofReal
    have hr := (Nat.le_mul_of_pos_right _ (show 0 < cells i l by unfold cells; positivity)).trans
      (BlockChoice.fits i l hk hl ht)
    have hu := (close i _ hr (G i) (D i)).trans (hi _ _ (hD i) hg)
    linarith only [(abs_le.mp hu).1,(abs_le.mp hu).2]

end

end FormalProof4FHE.LWE.GSWOneCircular.UniformMarks
