import FormalProof4FHE.LWE.GSWOneCircularRowSwapPrice

/-! # Whole-row permutations with every public column intact -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.RowSwap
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
open WordSwap (Apart side opposite)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary

/-! ## Keeping every public row in its original order -/

section

variable (k : ℕ) {u l : ℕ}
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "offer" => ViewObserver k
local notation "mark" => stamp (native k) (publicSamples k)
local notation "rawTest" D:arg => liftObserver (native k) (dimension k) (publicSamples k) D
local notation "Col" => Fin (count k)
local notation "S" => StoredParity.Circuit.wires k
local notation "Body" => Correction.Affine.Body k
local notation "Sel" => Fin u ↪ Fin (dimension k)

open NativeParity (Control conditional advantage_le control_of_offset)
open NativeAux (mix combined combine)
open NativeHints (observeBody translated)
variable {r b : ℕ} {δ : ℝ}

noncomputable def active (j : Col) := decide (Control k j)

theorem mix_same (s : Ks) :
    mix k (active k) (offset s (mark s)) 0 = offset s (mark s) := by
  funext j
  by_cases hc : Control k j
  · simp [active,NativeAux.mix,hc]
  have hh := not_not.mp (mt (control_of_offset k s j) hc)
  simp [NativeAux.mix,hh]

theorem mix_zero : mix k (active k) 0 0 = 0 := by
  funext j
  simp [NativeAux.mix]

local notation "blockTest" D:arg y:arg => combined k (active k) D y
local notation "publicData" s:arg => translated k s (0,0)

theorem interpret (s : Ks) (v : Body) (D : offer) :
    observeBody k D s v = run (fresh k) s (0,v) (rawTest D) := by
  simp only [observeBody,NativeHints.translated,score,run,liftObserver,
    map_eq_bind_pure_comp,Function.comp_def,
    bind_assoc,LawfulMonad.pure_bind]

theorem two_stages (D : offer) (s : Ks) (v : Body) :
    run (fresh k) s (0,mix k (active k) v 0) (rawTest D) =
      expectation (publicData s) (fun y ↦ run (fresh k) s (0,v) (rawTest (blockTest D y))) := by
  simp only [← interpret]
  rw [← NativeAux.pair_law]
  simp only [observeBody,score,PartialSearch.event]

/-- Condition first on all public data. Inside the test, the chosen
pairs now cover only the control columns. -/
def Local (b : ℕ) (e f : Sel) (D : offer) :=
  ∀ y, Cover b e f (rawTest (blockTest D y))

theorem pairwise (P : Polynomial ℕ) (hp : Price k u ((queryPoly P).eval k) b δ)
    (s : Ks) (e f : Sel) (h : Apart e f)
    (he : ∀ i, s (e i) = true) (hf : ∀ i, s (f i) = false)
    (D : offer) (hd : Mixture S D (P.eval k)) (hc : Local k b e f D) :
    |run (fresh k) s (mark s) (rawTest D) - run (fresh k) s 0 (rawTest D)| ≤ δ + δ := by
  rw [NativeParity.offset_run (fresh k) s (mark s),← mix_same k s,two_stages]
  have hz : (0 : Obs) = (0,mix k (active k) 0 0) := by rw [mix_zero]; rfl
  rw [hz,two_stages]
  apply iid_average
  intro y _
  have hy := (NativeAux.combined_small k (active k) D hd).1 y
  exact (abs_sub_le _ _ _).trans (add_le_add
    (compare k P hp s e f h he hf _ _ hy (hc y))
    ((abs_sub_comm _ _).le.trans (compare k P hp s e f h he hf _ _ hy (hc y))))

end

/-! ## Order information on the original fresh key -/

section

variable (k : ℕ) {u l : ℕ}
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "mark" => stamp (native k) (publicSamples k)
local notation "rawTest" D:arg => liftObserver (native k) (dimension k) (publicSamples k) D
local notation "Pool" => Fin l × Bool ↪ Fin (dimension k)
local notation "S" => StoredParity.Circuit.wires k
local notation "Fee" => (1/2:ℝ)^k

open NativeParity (Control conditional advantage_le control_of_offset)
open NativeAux (mix combined combine)
open NativeHints (observeBody translated)
local notation "fair" => ($ᵗ (HelperEntropy.Observation k))
variable {r b : ℕ} {δ : ℝ}

def Covered (u b : ℕ) (P : Pool) (D : offer) :=
  ∀ (a : Fin u ↪ Fin l) (p : Bits u),
    Local k b (side P a p) (side P a (opposite p)) D

def pairs (d : ℕ → ℕ) := 3 * (d (atRoot k) + k)

theorem finite (P : Polynomial ℕ) (hp : Price k u ((queryPoly P).eval k) b δ)
    (hδ : 0 ≤ δ) (L : Pool) (hl : 3*(u+k) ≤ l)
    (D : Ks → offer) (hd : ∀ s, Mixture S (D s) (P.eval k))
    (hc : ∀ s, Covered k u b L (D s)) :
    conditional k D ≤ δ + δ + Fee := by
  have hh (s : Ks) :
      |run (fresh k) s (mark s) (rawTest (D s)) - run (fresh k) s 0 (rawTest (D s))| ≤
        δ + δ + NativeWord.penalty u (WordSwap.unequal L s) := by
    by_cases h : u ≤ (NativeWord.ones (WordSwap.unequal L s)).card
    · obtain ⟨a,p,he,hf⟩ := WordSwap.choose L s h
      exact le_add_of_le_of_nonneg
        (pairwise k P hp s _ _ (WordSwap.apart L a p) he hf (D s) (hd s) (hc s a p))
        (by unfold NativeWord.penalty; positivity)
    have ht := NativeWord.penalty_large _ (show (NativeWord.ones (WordSwap.unequal L s)).card ≤ u
      from le_of_not_ge h)
    have ha := NativeParity.run_range (fresh k) s (mark s) (rawTest (D s))
    have hb := NativeParity.run_range (fresh k) s 0 (rawTest (D s))
    exact abs_sub_le_iff.mpr ⟨by linarith [ha.2,hb.1],by linarith [hb.2,ha.1]⟩
  refine (Finset.expect_le_expect (s := Finset.univ) (fun s _ ↦ hh s)).trans ?_
  rw [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty,
    WordSwap.fair L (NativeWord.penalty u)]
  exact add_le_add le_rfl (NativeWord.penalty_le hl)

def Reads (d : ℕ → ℕ) (b : ℕ) (D : offer) :=
  ∃ (l : ℕ) (L : Fin l × Bool ↪ Fin N), pairs k d ≤ l ∧ Covered k (d (atRoot k)) b L D

theorem original (d : ℕ → ℕ) (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
    (P J : Polynomial ℕ) (D : ∀ i, ViewObserver i) (he : Small D P)
    (hc : ∀ᶠ i in atTop, Reads i d (J.eval i) (D i)) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) := by
  obtain ⟨ε,hε,h⟩ := price d hd hl (queryPoly P) J
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add (negligible_ofReal_add hε hε)
    DiscreteGaussianTail.half_pow_negligible)
  filter_upwards [h,hc] with i hi hh
  obtain ⟨l,L,hL,hr⟩ := hh
  exact ENNReal.ofReal_le_ofReal ((NativeParity.advantage_le i _).trans
    (finite i P hi.2 hi.1 L hL (fun _ ↦ D i) (fun _ ↦ he i) (fun _ ↦ hr)))

end

end FormalProof4FHE.LWE.GSWOneCircular.RowSwap
