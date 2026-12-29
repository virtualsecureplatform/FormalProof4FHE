import FormalProof4FHE.LWE.GSWOneCircularPositiveSetCount

/-! # The true key with one public addition on a uniform set -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PositiveSet
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction hiding mass
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open ActiveSet (Full)
open IntervalCover (noise)
open DigitSlice (Observers)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open FreeSet (aux)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow)

open OuterLWE (Close)

open IntervalOrder (atSet)

section

variable (k : ℕ)
local notation "W" => width k
local notation "I" => Fin (dimension k)
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "view" => StoredParity.Circuit.View k
local notation "R" => ZMod (modulus k)
local notation "signal" => StoredParity.signal (native k) (publicSamples k)
local notation "Rows" => Finset (Fin (dimension k))
local notation "w" => width (FreeSet.index k)
local notation "D₀" => aux k
local notation "δ₀" => IntervalBits.loss k (width (FreeSet.index k))
local notation "µ" => noise k
local notation "idealView" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "mark" => stamp (native k) (publicSamples k)
local notation "S" => StoredParity.Circuit.wires k
local notation "pureD" f:arg => (fun X ↦ (pure (f X) : ProbComp Bool))
local notation "fee" ε:arg => IntervalFifteen.price k ε
local notation "adv" => advantage (native k) (dimension k) (publicSamples k) (noise k)
local notation "dir" A:arg => -ActiveProducts.correction k A
local notation "rare" => (1/2:ℝ)^k
local notation "p" => (k+1)^2

noncomputable def error (ε δ : ℝ) :=
  (↑(p : ℕ):ℝ)*(δ + δ₀ + fee ε) + rare + fee ε

theorem real_bound (hk : FreeSet.Ready k) {D : offer} {b : ℕ} (hd : Mixture S D b)
    {ε : ℝ} (hc : ∀ f : view → Bool, Builds S {f} b → Close k µ (pureD f) D₀ ε) :
    IntervalFifteen.bias k mark D ≤
      (↑(p : ℕ):ℝ) * (mean k D + δ₀ + fee ε) + rare := by
  let _ : Nonempty (sets k) := IntervalOrder.nonempty k (plenty k hk)
  let H (A : Rows) (s : Ks) := |atSet k D A s - score idealView D|
  have he : (𝔼 A ∈ sets k, 𝔼 s, H A s) ≤ fee ε := by
    rw [ActiveSet.subtype_mean]
    exact IntervalOrder.average k (plenty k hk) hd hc
  have hv : 0 ≤ δ₀ := by unfold IntervalBits.loss Reduction.loss; positivity
  have hn : (sets k).Nonempty := by
    obtain ⟨A⟩ := (inferInstance : Nonempty (sets k))
    exact ⟨_,A.property⟩
  refine (average k hk _ (fun s A ↦ residual k D s A + δ₀ + H A s)
    (unit k D) (fun _ _ _ ↦ add_nonneg (add_nonneg (abs_nonneg _) hv) (abs_nonneg _))
    (fun _ _ ha ↦ cell k D _ ha)).trans ?_
  simp only [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty,
    Finset.expect_const hn]
  exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl he) (by positivity)) le_rfl

theorem finite (hk : FreeSet.Ready k) {D : offer} {b : ℕ} (hd : Mixture S D b)
    {ε : ℝ} (hc : ∀ f : view → Bool, Builds S {f} b → Close k µ (pureD f) D₀ ε) :
    adv D ≤ error k ε (mean k D) :=
  (IntervalFifteen.compare k D).trans (add_le_add (real_bound k hk hd hc)
    (IntervalFifteen.pure_bound k hd 0 (fun _ hf ↦ ActiveSet.zero_bias k hk _ (hc _ hf))))

theorem addition (D : offer) (s : Ks) (A : Rows) :
    moved k D s A = IntervalDepth.observe k µ D s (signal s + dir A) := by
  rw [← sub_eq_add_neg]
  rfl

theorem positive (A : Rows) (i j : I) (l : Fin W) :
    (dir A) (levelRow k (i,j.succ) l) =
      if (i ∈ A ∧ j ∈ A ∧ i ≠ j) ∧ W-w ≤ l.val then (2:R)^l.val else 0 := by
  erw [Pi.neg_apply,ActiveProducts.pair]
  split <;> simp

end
local notation "regular" => OuterLWE.Secure FreeSet.index aux

theorem small_error {ε δ : ℕ → ℝ} (he : negligible (fun k ↦ ENNReal.ofReal (ε k)))
    (hd : negligible (fun k ↦ ENNReal.ofReal (δ k))) :
    negligible (fun k ↦ ENNReal.ofReal (error k (ε k) (δ k))) := by
  have hp := IntervalFifteen.price_small he
  have hh := scaled ((Polynomial.X+1)^2)
    (negligible_ofReal_add (negligible_ofReal_add hd ActiveProducts.loss_small) hp)
  simp only [Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one] at hh
  exact negligible_ofReal_add
    (negligible_ofReal_add hh DiscreteGaussianTail.half_pow_negligible) hp

theorem security (hl : regular) (P : Polynomial ℕ) (D : Observers) (hd : Small D P)
    (h : negligible (fun i ↦ ENNReal.ofReal (mean i (D i)))) : DigitSlice.Secure noise D := by
  obtain ⟨ε,he,hc⟩ := OuterLWE.family hl P
  refine negligible_of_eventuallyLE ?_ (small_error he h)
  filter_upwards [FreeSet.ready] with i hi
  exact ENNReal.ofReal_le_ofReal (finite i hi (hd i) (hc i))

def Stable := ∀ (P : Polynomial ℕ) (D : Observers), Small D P →
  negligible (fun i ↦ ENNReal.ofReal (mean i (D i)))

theorem sufficient (hl : regular) (h : Stable) : Full := fun P D hd ↦
  security hl P D hd (h P D hd)

end FormalProof4FHE.LWE.GSWOneCircular.PositiveSet
