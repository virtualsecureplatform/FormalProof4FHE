import FormalProof4FHE.LWE.GSWOneCircularProjectionConcentrationMatrix

/-! # Conditional transfer to dithered projections of fresh keys -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ProjectionConcentration
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open FormalProof4FHE.BlockBinary
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open HelperEntropy (padding)
open Mini.Remix (atRoot smaller)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open Extrapolate (score)
open TFHE.NoiseBounds
open NativeBias (uniform_average)
open NativeOrientation (unpacked shiftedMean)
open NativeDisclosure (showBits restored)
open NativeWindow (sample sample_size)
open OrientationBudget (rounds ratio)
open ProjectionSize (Enough)

open LeftoverHash (binarySubsetSum)
open NativeBias (correlated independentMean)
open HelperEntropy (exchange)

open NativeBias (replace coins refresh columns shortMask takeRows)
open NativeAux (abs_average)
open Amplify (swapE pure_flag)
open NativeHints (translated)
open HelperEntropy (modulus_split)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

/-! ## An average over simulated masks at a fixed secret -/

section

variable (k : ℕ) (d : ℕ → ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k

local notation "Vq" => ZMod (modulus (atRoot k))
local notation "Q" => ZMod (modulus k)
local notation "Tmat" => Fin N → (Fin (d (atRoot k)) → ZMod (modulus (atRoot k)))
local notation "Low" => Matrix (Fin N) (Fin M) (ZMod (padding k))

local notation "coinLaw" => ProbComp.sampleIID (count k) (NativeBias.coins
  (d (atRoot k)) (count (atRoot k)+count (atRoot k)) (narrow (atRoot k)))
local notation "freshLaw" => ProbComp.sampleIID (count k) (fresh k)

local notation "scaleOK" => atRoot k ≤ k

local notation "Poly" => Polynomial ℕ

local notation "Wmat" => Matrix (Fin N) (Fin M) Vq
open NativeBias (evaluate dither errors_bound)
open ProjectionSize (simulate low)
open Mini.Remix (index_negligible)

theorem average {X Y : Type} [Fintype X] [Fintype Y]
    (f g : X → Y → ℝ) {ε : ℝ} [Nonempty X]
    (h : ∀ x, (𝔼 y, |f x y - g x y|) ≤ ε) :
    (𝔼 y, |(𝔼 x, f x y) - 𝔼 x, g x y|) ≤ ε := by
  simp_rw [← Finset.expect_sub_distrib]
  refine (Finset.expect_le_expect fun _ _ ↦ Finset.abs_expect_le _ _).trans ?_
  rw [Finset.expect_comm]
  exact Finset.expect_le Finset.univ_nonempty fun _ _ ↦ h _

noncomputable def uncompressed (s : Ks) (F : Obs → Bool) (c : Low) (e : Fin M → Q) :=
  𝔼 Z : Wmat, flag (evaluate s F c e Z = true)

noncomputable def compressed (s : Ks) (F : Obs → Bool) (c : Low) (e : Fin M → Q) (T : Tmat) :=
  expectation (coinLaw) fun x ↦ flag (evaluate s F c e (shortMask (takeRows k) x T) = true)

noncomputable def actual (s : Ks) (F : Obs → Bool) (T : Tmat) :=
  𝔼 c : Low, expectation (coinLaw) fun x ↦ expectation (freshLaw) fun e ↦
    flag (evaluate s F c e (shortMask (takeRows k) x T) = true)

theorem contract (hk : scaleOK) (s : Ks) (F : Obs → Bool) {ε : ℝ}
    (h : ∀ c e, (𝔼 T, |uncompressed k s F c e - compressed k d s F c e T|) ≤ ε) :
    (𝔼 T, |NativeHints.fixed k s F - actual k d s F T|) ≤ ε := by
  have hc : NativeHints.fixed k s F =
      𝔼 c, expectation (freshLaw) fun e ↦ uncompressed k s F c e := by
    unfold NativeHints.fixed
    rw [HelperEntropy.uniform (modulus_split k hk)]
    simp only [uncompressed,exchange,NativeBias.evaluate]
  have hh (T : Tmat) : actual k d s F T =
      𝔼 c, expectation (freshLaw) fun e ↦ compressed k d s F c e T := by
    unfold actual compressed
    exact Finset.expect_congr rfl fun _ _ ↦ swapE _ _ _
  simp only [hc,hh]
  exact average _ _ fun c ↦ mean _ _ _ fun e ↦ h c e

theorem uniform (hd : ∀ i, d i ≤ dimension i) (hl : Hard d) (P : Poly) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (s : Bits (dimension i)) (F : HelperEntropy.Observation i → Bool),
      Builds (HelperEntropy.signals i) {F} (P.eval i) →
      (𝔼 T, |NativeHints.fixed i s F - actual i d s F T|) ≤ ε i := by
  let J := (HelperEntropy.work P).comp (Polynomial.X^2)
  choose G hg hm using fun j ↦ Amplify.best_circuit j d ((doubled J).eval j)
  have he := index_negligible (hl (doubled J) G hg)
  refine ⟨_,small_root he,?_⟩
  filter_upwards [smaller] with i hi
  intro s F hF
  apply contract i d hi
  intro c e
  apply masks (takeRows i) (narrow (atRoot i)) (evaluate s F c e)
  intro j x b a
  exact hm (atRoot i) _ (doubled_size (atRoot i) d (hd _) J _
    (ProjectionSize.compile i d (hd _) P hi s hF c e j x) b a)

end

/-! ## Dithered responses under a common projection matrix -/

section

variable (k : ℕ) (d : ℕ → ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "Ks" => Bits (dimension k)
local notation "im" => Fin (d (atRoot k)) → ZMod (modulus (atRoot k))
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "offer" => ViewObserver k

local notation "idx" => atRoot k
local notation "Tmat" => Fin N → (Fin (d (atRoot k)) → ZMod (modulus (atRoot k)))
local notation "Low" => Matrix (Fin N) (Fin M) (ZMod (padding k))
local notation "O" => StoredParity.Circuit.View k

local notation "coinLaw" => ProbComp.sampleIID (count k) (NativeBias.coins
  (d (atRoot k)) (count (atRoot k)+count (atRoot k)) (narrow (atRoot k)))
local notation "freshLaw" => ProbComp.sampleIID (count k) (fresh k)

local notation "scaleOK" => atRoot k ≤ k
local notation "hdim" => d (atRoot k) ≤ dimension (atRoot k)

local notation "tax" => HelperEntropy.charge k

open NativeBias (evaluate dither errors_bound)
open ProjectionSize (simulate low)
open Mini.Remix (index_negligible)

def experiment (hk : scaleOK) (T : Tmat) (z : im) : ProbComp O := do
  let c ← $ᵗ Low
  let x ← coinLaw
  let e ← freshLaw
  return save (simulate k d hk c x T e z)

theorem score_eq (hk : scaleOK) (T : Tmat) (z : im) (F : offer) :
    score (experiment k d hk T z) F =
      𝔼 c, expectation (coinLaw) fun x ↦ expectation (freshLaw)
        fun e ↦ Pr[= true | F (save (simulate k d hk c x T e z))].toReal := by
  simp only [score,experiment,bind_assoc,PartialSearch.event,expectation_pure,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]

theorem shift (hk : scaleOK) (hs : hdim) (h : ℕ) (hh : Enough k h)
    (T : Tmat) (z b : im) (F : offer) :
    |score (experiment k d hk T (z + low k d h b)) F -
      score (experiment k d hk T (z + dither b)) F| ≤ tax := by
  rw [score_eq,score_eq]
  refine uniform_average _ _ fun c ↦ NativeBias.iid_average _ _ _ fun x _ ↦ ?_
  simpa only [add_zero] using ProjectionSize.flood k d hs hk h hh c x T z b 0 F

theorem noise (hk : scaleOK) (hs : hdim) (T : Tmat) (s : Ks)
    (f : O → Bool) (b : im) :
    |actual k d s (NativeHints.read k f 0) T -
      score (experiment k d hk T (binarySubsetSum T s + dither b)) (fun X ↦ pure (f X))| ≤
      NativeBias.tax k := by
  rw [score_eq]
  refine uniform_average _ _ fun c ↦ NativeBias.iid_average _ _ _ fun x hx ↦ ?_
  have he := NativeBias.absorb (takeRows k) (modulus_split k hk) c x
    (errors_bound _ _ (narrow_support_bound idx) _ hx)
    T b s (wideRadius k) (retries k) (NativeHints.read k f 0)
  simpa only [NativeHints.read,add_zero,pure_flag,simulate] using!
    he.trans (ProjectionSize.cost_le k d hs)

theorem deterministic (hk : scaleOK) (hs : hdim) (h : ℕ) (hh : Enough k h)
    (s : Ks) (f : O → Bool) {ε : ℝ}
    (hf : (𝔼 T, |NativeHints.fixed k s (NativeHints.read k f 0) -
      actual k d s (NativeHints.read k f 0) T|) ≤ ε) (b : im) :
    (𝔼 T, |score (translated k s 0) (fun X ↦ pure (f X)) -
      score (experiment k d hk T (binarySubsetSum T s + low k d h b)) (fun X ↦ pure (f X))|) ≤
      ε + (NativeBias.tax k + tax) := by
  rw [NativeHints.read_fixed]
  have hc := Finset.expect_le Finset.univ_nonempty (fun T _ ↦ noise k d hk hs T s f b)
  have ht := Finset.expect_le Finset.univ_nonempty (fun T _ ↦
    shift k d hk hs h hh T (binarySubsetSum T s) b (fun X ↦ pure (f X)))
  refine le_trans ?_ (add_le_add hf (add_le_add hc ht))
  rw [← Finset.expect_add_distrib,← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun T _ ↦ ?_
  refine (abs_sub_le _ _ _).trans (add_le_add le_rfl ?_)
  rw [abs_sub_comm (score (experiment k d hk T (_ + low k d h b)) _)]
  exact abs_sub_le _ _ _

end

/-! ## Concentration for all polynomial stored observers -/

section

variable (k : ℕ) (d : ℕ → ℕ)
local notation "Ks" => Bits (dimension k)
local notation "S" => StoredParity.Circuit.wires k
local notation "offer" => ViewObserver k

local notation "scaleOK" => atRoot k ≤ k

local notation "Poly" => Polynomial ℕ

open NativeBias (evaluate dither errors_bound)
open ProjectionSize (simulate low)
open Mini.Remix (index_negligible)

theorem randomized {X Y : Type} [Fintype X] [Fintype Y] {S₀ : Signals X} {t : ℕ}
    (P : ProbComp X) (Q₀ : Y → ProbComp X) (f : X → ProbComp Bool)
    (hf : Mixture S₀ f t) {ε : ℝ}
    (h : ∀ g : X → Bool, Builds S₀ {g} t →
      (𝔼 y, |score P (fun x ↦ pure (g x)) - score (Q₀ y) (fun x ↦ pure (g x))|) ≤ ε) :
    (𝔼 y, |score P f - score (Q₀ y) f|) ≤ ε := by
  obtain ⟨I,hi,p,g,hp,hs,hg,he⟩ := hf
  let G := fun i x ↦ (pure (g i x) : ProbComp Bool)
  have hw (A : ProbComp X) : score A f = ∑ i, p i * score A (G i) := Sketch.linear A f p G he
  simp only [hw,← Finset.sum_sub_distrib,← mul_sub]
  refine le_trans (Finset.expect_le_expect fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _) ?_
  simp only [abs_mul,abs_of_nonneg (hp _),Finset.expect_sum_comm,← Finset.mul_expect]
  refine (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (h _ (hg i)) (hp i)).trans ?_
  rw [← Finset.sum_mul,hs,one_mul]

/-- Fix an arbitrary secret and low-digit seed in advance. The expectation
of the absolute conditional score difference is negligible over T. -/
def Concentrated (hk : scaleOK) (h a : ℕ) (ε : ℝ) :=
  ∀ (s : Ks) (F : offer), Mixture S F a → ∀ b,
    (𝔼 T, |score (translated k s 0) F -
      score (experiment k d hk T (binarySubsetSum T s + low k d h b)) F|) ≤ ε

theorem transfer (hd : ∀ i, d i ≤ dimension i) (hl : Hard d) (P : Poly) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ hi, ∀ h, Enough i h → Concentrated i d hi h (P.eval i) (ε i) := by
  obtain ⟨ε,he,h⟩ := uniform d hd hl (queryPoly P)
  refine ⟨_,negligible_ofReal_add he
    (negligible_ofReal_add NativeBias.tax_small HelperEntropy.charge_small),?_⟩
  filter_upwards [h] with i hi
  intro hk j hj s F hf b
  refine randomized _ _ F hf fun f hF ↦ ?_
  exact deterministic i d hk (hd _) j hj s f
    (hi s _ (NativeHints.read_gates i P f hF 0)) b

end

end FormalProof4FHE.LWE.GSWOneCircular.ProjectionConcentration
