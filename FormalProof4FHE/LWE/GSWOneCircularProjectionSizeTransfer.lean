import FormalProof4FHE.LWE.GSWOneCircularNativeWindowSecurity
import FormalProof4FHE.LWE.GSWOneCircularMaskCellDimension

/-! # Variable binary LWE dimension in the mask comparison -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ProjectionSize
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

open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Mini.Remix (atRoot smaller)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open Mini.Remix (square_bound index_negligible poly_mono)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open LeftoverHash (binarySubsetSum)
open Extrapolate (score)
open NativeBias (takeRows lifted coins dither pay uniform_average iid_average mean_uniform mean_law
  correlated independentMean)
open TFHE.NoiseBounds

/-! ## Compressing to any smaller binary LWE dimension -/

section

variable (k : ℕ) (d : ℕ → ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k

local notation "idx" => atRoot k
local notation "D" => d (atRoot k)
local notation "R" => (count (atRoot k)+count (atRoot k))
local notation "V" => ZMod (modulus (atRoot k))
local notation "Q" => ZMod (modulus k)
local notation "Low" => Matrix (Fin N) (Fin M) (ZMod (padding k))
local notation "Seeds" => Fin M → Bits D × (Fin R → V) × (Fin R → V)

local notation "Src" => HelperEntropy.signals k
local notation "hdim" => d (atRoot k) ≤ dimension (atRoot k)

noncomputable def fixedPoint (hk : idx ≤ k) (s : Ks) (F : Obs → Bool) :=
  NativeBias.point (takeRows k) (modulus_split k hk) D (fresh k) (narrow idx) s F

theorem compile (hs : hdim) (P : Polynomial ℕ) (hk : idx ≤ k) (s : Ks) {F : Obs → Bool}
    (hf : Builds Src {F} (P.eval k)) (c : Low) (e : Fin M → Q) (j : Fin M) (x : Seeds) :
    Builds (inputs d idx) {NativeBias.reduction (takeRows k) s F c e j x}
      (((HelperEntropy.work P).comp (Polynomial.X^2)).eval idx) := by
  have hw : width idx ≤ width k := Nat.pow_le_pow_left (Nat.succ_le_succ hk) _
  have ht := NativeBias.reduce_gates (takeRows k) (l := width k - width idx) (w := width idx)
    rfl (show modulus idx = 2^width idx by unfold modulus; rfl) (modulus_split k hk)
    s (F := F) (a := P.eval k) (by rw [Nat.sub_add_cancel hw]; exact hf) c e j x
  rw [Nat.sub_add_cancel hw] at ht
  apply ht.budget
  refine le_trans ?_ (work_bound k P hk)
  dsimp only [HelperEntropy.totalCost,Affine.Lossy.Gates.rowCost,Affine.Lossy.Gates.dotCost,adder]
  gcongr

theorem cost_le (hs : hdim) :
    Reduction.loss M (wideRadius k) (retries k)
      (NativeBias.radiusCost N D (padding k) (narrowPrecision idx)) ≤ NativeBias.tax k := by
  unfold NativeBias.tax NativeBias.movement NativeBias.radiusCost Reduction.loss
  gcongr

end

/-! ## Circuit comparison for the chosen LWE dimension -/

section

variable (k : ℕ) (d : ℕ → ℕ)

theorem comparison (hd : ∀ i, d i ≤ dimension i) (hl : Hard d) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (hi : atRoot i ≤ i) (s : Bits (dimension i))
        (F : HelperEntropy.Observation i → Bool),
        Builds (HelperEntropy.signals i) {F} (P.eval i) →
          |fixed i s F - fixedPoint i d hi s F| ≤ ε i := by
  let J := (HelperEntropy.work P).comp (Polynomial.X^2)
  choose G hg hm using fun j ↦ Amplify.best_circuit j d (J.eval j)
  let δ (j : ℕ) := cost d (atRoot j) (G (atRoot j))
  have hδ : negligible (fun i ↦ ENNReal.ofReal ((count i : ℝ) * δ i)) := by
    simpa only [rowPolynomial_eval] using scaled rowPolynomial (index_negligible (hl J G hg))
  refine ⟨_,negligible_ofReal_add hδ NativeBias.tax_small,?_⟩
  filter_upwards with i
  intro hi s F hf
  refine le_trans ?_ (add_le_add le_rfl (cost_le i d (hd _)))
  refine NativeBias.finite (d := d (atRoot i)) (takeRows i) (modulus_split i hi) (wideRadius i) (retries i)
    (narrowPrecision (atRoot i)) _ (narrow_support_bound (atRoot i)) s F ?_
  intro c e j x
  exact hm (atRoot i) _ (compile i d (hd _) P hi s hf c e j x)

end

/-! ## Comparison after storage and averaging the observer coins -/

section

variable (k : ℕ) (d : ℕ → ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "im" => Fin (d (atRoot k)) → ZMod (modulus (atRoot k))
local notation "S" => StoredParity.Circuit.wires k
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "offer" => ViewObserver k

local notation "idx" => atRoot k
local notation "D" => d (atRoot k)
local notation "R" => (count (atRoot k)+count (atRoot k))
local notation "V" => ZMod (modulus (atRoot k))
local notation "Q" => ZMod (modulus k)
local notation "Tmat" => Fin N → (Fin (d (atRoot k)) → ZMod (modulus (atRoot k)))
local notation "Low" => Matrix (Fin N) (Fin M) (ZMod (padding k))
local notation "Seeds" => Fin M → Bits D × (Fin R → V) × (Fin R → V)
local notation "O" => StoredParity.Circuit.View k

local notation "coinLaw" => ProbComp.sampleIID (count k) (NativeBias.coins
  (d (atRoot k)) (count (atRoot k)+count (atRoot k)) (narrow (atRoot k)))
local notation "freshLaw" => ProbComp.sampleIID (count k) (fresh k)

def simulate (hk : idx ≤ k) (c : Low) (x : Seeds) (T : Tmat) (e : Fin M → Q) (z : im) :=
  lifted (takeRows k) (modulus_split k hk) c x T e z

def shiftedView (hk : idx ≤ k) (s : Ks) (w : Obs) : ProbComp O := do
  let c ← $ᵗ Low
  let x ← coinLaw
  let T ← $ᵗ (Tmat)
  let b ← $ᵗ (im)
  let e ← freshLaw
  return save (simulate k d hk c x T e (binarySubsetSum T s + dither b) + w)

theorem score_shifted (hk : idx ≤ k) (s : Ks) (w : Obs) (F : offer) :
    Extrapolate.score (shiftedView k d hk s w) F =
      𝔼 c, expectation (coinLaw) fun x ↦
        𝔼 T, 𝔼 b, expectation (freshLaw) fun e ↦
          Pr[= true | F (save (simulate k d hk c x T e (binarySubsetSum T s + dither b) + w))].toReal := by
  simp only [Extrapolate.score,shiftedView,bind_assoc,PartialSearch.event,expectation_pure,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]

theorem deterministic (hk : idx ≤ k) (s : Ks) (w : Obs) (f : O → Bool) :
    Extrapolate.score (shiftedView k d hk s w) (fun X ↦ pure (f X)) =
      fixedPoint k d hk s (NativeHints.read k f w) := by
  simp only [score_shifted,Amplify.pure_flag]
  rfl

def Transfer (hk : idx ≤ k) (a : ℕ) (ε : ℝ) :=
  ∀ (s : Ks) (w : Obs) (F : offer), Mixture S F a →
    |Extrapolate.score (translated k s w) F - Extrapolate.score (shiftedView k d hk s w) F| ≤ ε

theorem transfer (hd : ∀ i, d i ≤ dimension i) (hl : Hard d) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ hi, Transfer i d hi (P.eval i) (ε i) := by
  obtain ⟨ε,he,h⟩ := comparison d hd hl (queryPoly P)
  refine ⟨ε,he,?_⟩
  filter_upwards [h] with i hi
  intro hk s w F hF
  obtain ⟨f,hf,hm⟩ := fix F hF (translated i s w) (shiftedView i d hk s w)
  refine hm.trans ?_
  rw [Extrapolate.delta,read_fixed,deterministic]
  exact hi hk s _ (read_gates i P _ hf w)

end

end FormalProof4FHE.LWE.GSWOneCircular.ProjectionSize
