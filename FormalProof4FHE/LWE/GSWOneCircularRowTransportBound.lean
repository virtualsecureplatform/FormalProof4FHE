import FormalProof4FHE.LWE.GSWOneCircularRowTransportPhase

/-! # Bounding a stored observer after a change of variables for each secret -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.RowTransport
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open Extrapolate (score)
open Mini.Remix (atRoot smaller)
open NativeBias (uniform_average iid_average)
open LeftoverHash (binarySubsetSum)
open TFHE.NoiseBounds
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)

open NativeParity (accept offset)
open NativePublic (run)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary

open SecretCube (act Ready)
open ResponseLabel (gap)
open NativeShift (shifted)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe_blank)

/-! ## Controlling tests on the relabeled input -/

section

variable (k : ℕ) {u l : ℕ}
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "offer" => ViewObserver k
local notation "mark" => stamp (native k) (publicSamples k)
local notation "rawTest" D:arg => liftObserver (native k) (dimension k) (publicSamples k) D
local notation "S" => StoredParity.Circuit.wires k
local notation "Tickets" => Bits u

open NativeParity (Control conditional advantage_le control_of_offset)
open NativeAux (mix combined combine)
open NativeHints (observeBody translated)

local notation "Block" => Matrix (Fin u) (Fin (count k)) (ZMod (modulus k))
variable {r b : ℕ} {δ : ℝ}

/-- The observer is constant or at least u disjoint pairs with
different bits can be exchanged without changing its acceptance. -/
def Quiet (u : ℕ) (s : Ks) (D : offer) :=
  (∃ c, ∀ X, accept (rawTest D) X = c) ∨
  ∃ L : Fin u × Fin 1 × Bool ↪ Fin N, Ready L s ∧
    ∀ x X, accept (rawTest D) (act k L x X) = accept (rawTest D) X

def Covers (u b : ℕ) (s : Ks) (D G : offer) :=
  ∃ (f : Obs → Obs) (E F : offer), Preserves s f ∧
    Mixture S E b ∧ Quiet k u s E ∧ Mixture S F b ∧ Quiet k u s F ∧
    (∀ X, accept (rawTest E) X ≤ accept (rawTest D) (f X)) ∧
    (∀ X, accept (rawTest D) (f X) ≤ accept (rawTest E) X + accept (rawTest F) X) ∧
    ∀ X, accept (rawTest F) X ≤ accept (rawTest G) (f X)

theorem controlled (P : Polynomial ℕ)
    (hp : RowSwap.Price k u ((queryPoly P).eval k) 1 δ) (hδ : 0 ≤ δ)
    (s : Ks) (D : offer) (hd : Mixture S D (P.eval k)) (hq : Quiet k u s D) :
    gap k s D ≤ δ + δ := by
  rcases hq with ⟨c,hc⟩|⟨L,hs,hL⟩
  · have he (Z : Obs) : run (fresh k) s Z (rawTest D) = c := by
      unfold NativeParity.accept at hc
      simp only [run,Tangent.Clique.Direct.Reorder.Block.Fixed.expand,Sketch.accept,hc,
        ← Finset.sum_mul,Tangent.Clique.Direct.Reorder.Block.Fixed.total,one_mul]
    rw [gap,he,he,sub_self,abs_zero]
    exact add_nonneg hδ hδ
  have ha (x : Tickets) (Z : Obs) :
      run (fresh k) s Z (SecretCube.study k L x D) = run (fresh k) s Z (rawTest D) :=
    le_antisymm (compare_run _ _ _ _ _ (fun X ↦ (hL x X).le))
      (compare_run _ _ _ _ _ (fun X ↦ (hL x X).ge))
  have ht := SecretCube.per_key k L P hp s hs D hd
  simp only [SecretCube.localGap,ha,Finset.expect_const Finset.univ_nonempty] at ht
  exact ht

theorem single (P : Polynomial ℕ)
    (hp : RowSwap.Price k u ((queryPoly P).eval k) 1 δ) (hδ : 0 ≤ δ)
    (s : Ks) (D G : offer) (hc : Covers k u (P.eval k) s D G) :
    gap k s D ≤ (δ+δ) + (δ+δ) + run (fresh k) s 0 (rawTest G) := by
  obtain ⟨f,E,F,hf,he,hq,hh,hr,ha,hb,hw⟩ := hc
  refine le_trans (bound (fresh k) s (mark s) (rawTest D) (rawTest E) (rawTest F)
    (rawTest G) f hf ha hb hw) ?_
  exact add_le_add (add_le_add (controlled k P hp hδ s E he hq)
    (controlled k P hp hδ s F hh hr)) le_rfl

end

/-! ## Accounting for exceptions on the original views -/

section

variable (k : ℕ) {u l : ℕ}
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "rawTest" D:arg => liftObserver (native k) (dimension k) (publicSamples k) D
local notation "gapOf" => advantage (native k) N (publicSamples k) (fresh k)
local notation "S" => StoredParity.Circuit.wires k
local notation "pub" => publicSamples k

open NativeParity (Control conditional advantage_le control_of_offset)
open NativeAux (mix combined combine)
open NativeHints (observeBody translated)

local notation "Block" => Matrix (Fin u) (Fin (count k)) (ZMod (modulus k))
variable {r b : ℕ} {δ : ℝ}

local notation "quota" => NativeHints.budget k
local notation "idealView" => GSWOneCircular.ideal (native k) N pub
local notation "byKey" => Bits (dimension k) → ViewObserver k

noncomputable def exception (G : byKey) : ℝ := 𝔼 s, score idealView (G s)

theorem rate (G : byKey) :
    exception k G = 𝔼 X, 𝔼 s, accept (rawTest (G s)) X := by
  rw [exception,Finset.expect_comm]
  refine Finset.expect_congr rfl fun s _ ↦ ?_
  simp only [score,GSWOneCircular.ideal,map_eq_bind_pure_comp,Function.comp_def,bind_assoc,
    LawfulMonad.pure_bind,BlockBinary.probOutput_bind_uniform_fintype_toReal,
    ← Fintype.expect_eq_sum_div_card]
  rfl

theorem zero_gap (G : byKey) (s : Ks) :
    run (fresh k) s 0 (rawTest (G s)) = observe k (G s) s (blank k) := by
  rw [observe_blank]
  simp only [run,add_zero]

theorem zero_mean (G : byKey) :
    (𝔼 s, run (fresh k) s 0 (rawTest (G s))) ≤ AdviceRank.gap k G + exception k G := by
  rw [AdviceRank.gap,exception,← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun s _ ↦ ?_
  rw [zero_gap,← sub_le_iff_le_add]
  exact le_abs_self _

def Certified (u b : ℕ) (D : offer) (G : byKey) :=
  (∀ s, Covers k u b s D (G s)) ∧ (∀ s, Mixture S (G s) b) ∧
    (AdviceRank.table k G).rank ≤ quota

theorem finite (P : Polynomial ℕ)
    (hp : RowSwap.Price k u ((queryPoly P).eval k) 1 δ) (hδ : 0 ≤ δ)
    {ε : ℝ} (ha : AdviceRank.Bound k (P.eval k) ε)
    (D : offer) (G : byKey) (hc : Certified k u (P.eval k) D G) :
    gapOf D ≤ (δ+δ) + (δ+δ) + (ε + exception k G) := by
  refine (NativeParity.advantage_le k D).trans ?_
  refine (Finset.expect_le_expect (s := Finset.univ)
    (fun s _ ↦ single k P hp hδ s D (G s) (hc.1 s))).trans ?_
  rw [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty]
  exact add_le_add le_rfl ((zero_mean k G).trans (add_le_add (ha G hc.2.1 hc.2.2) le_rfl))

end

section

open Tangent.Clique.Direct.MaskCell.Block.Dimension (raise_dimension)

theorem original (d : ℕ → ℕ) (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
    (P : Polynomial ℕ) (D : ∀ i, ViewObserver i)
    (G : ∀ i, Bits (dimension i) → ViewObserver i)
    (hc : ∀ᶠ i in atTop, Certified i (d (atRoot i)) (P.eval i) (D i) (G i))
    (hg : negligible (fun i ↦ ENNReal.ofReal (exception i (G i)))) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) := by
  obtain ⟨δ,hδ,h⟩ := RowSwap.price d hd hl (queryPoly P) 1
  obtain ⟨ε,hε,ha⟩ := AdviceRank.security (raise_dimension hd hl) P
  have hm := negligible_ofReal_add hδ hδ
  refine negligible_of_eventuallyLE ?_
    (negligible_ofReal_add (negligible_ofReal_add hm hm) (negligible_ofReal_add hε hg))
  filter_upwards [hc,h,ha] with i hc' hi ht
  rw [Polynomial.eval_one] at hi
  exact ENNReal.ofReal_le_ofReal (finite i P hi.2 hi.1 ht.2 (D i) (G i) hc')

end

end FormalProof4FHE.LWE.GSWOneCircular.RowTransport
