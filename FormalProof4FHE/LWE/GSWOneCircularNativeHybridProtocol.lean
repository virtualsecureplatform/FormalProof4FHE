import FormalProof4FHE.LWE.GSWOneCircularNativeHybridFactor

/-! # Transferring approximate protocol bounds to noisy projections -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeHybrid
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
variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "Ks" => Bits (dimension k)
local notation "im" => HelperEntropy.Image k
local notation "S" => StoredParity.Circuit.wires k
local notation "pub" => publicSamples k
local notation "g" => native k

open Mini.Remix (square_bound index_negligible poly_mono)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
local notation "Tmat" => Fin N → HelperEntropy.Image k

open IntervalCover.Circuit.Gates.Decode (queryPoly)
open LeftoverHash (binarySubsetSum)
open Extrapolate (score)
local notation "Family" => Bits (dimension k) → ViewObserver k
local notation "Scores" => HelperEntropy.Observation k → Bits (dimension k) → ℝ
local notation "ScaleOK" => (atRoot k ≤ k)

open NativeProtocol (atMessage orbit disclosed disclosed_le Efficient undo)
open Tangent.Clique (guessAt)

open NativeBias (dither dither_bound simulate shiftedView takeRows uniform_average
  iid_average pay payoff correlated independentMean mean_law mean_uniform)
open TFHE.NoiseBounds

open NativeCube (Room Enough lowBits)
variable {r b a : ℕ}
local notation "Price" => HelperEntropy.charge k
open NativeBias (Transfer)

local notation "cost" => NativeHints.loss k
local notation "Wide" => ((k+1)^5 ≤ remaining k)

local notation "MapX" => (Fin N → HelperEntropy.Image k) → HelperEntropy.Image k →
  HelperEntropy.Observation k
local notation "Budget" => NativeHints.budget k
open NativeProtocol (pull_rank Robust Approx)

theorem rank_cost (hs : Wide) (ψ : im → im) (Y : MapX) (F : Scores)
    (hr : (Matrix.of F).rank ≤ Budget) (hb : ∀ X s, |F X s| ≤ 1) :
    error k ψ (fun T z ↦ F (Y T z)) ≤ cost := by
  let J := fun (b : im) (s : Ks) T (z : im) ↦ F (Y T (z + ψ b)) s
  have hf (b : im) :
      (𝔼 s, |NativeHints.deviation s (J b s)|) ≤ cost := by
    have ht : NativeSpan.tableRank (J b) ≤ Budget :=
      (pull_rank F (fun a : (Tmat) × im ↦ Y a.1 (a.2 + ψ b)) id).trans hr
    rw [NativeHints.loss,Real.le_sqrt (by positivity) (by positivity)]
    exact (ranked _ ht (fun _ _ _ ↦ hb _ _)).trans (budget_le k hs)
  have he (s) : correlated ψ (fun T z ↦ F (Y T z)) s -
      independentMean (fun T z ↦ F (Y T z)) s = 𝔼 b, NativeHints.deviation s (J b s) := by
    have hu (T : Tmat) (b : im) : (𝔼 z, J b s T z) = 𝔼 z, F (Y T z) s :=
      Fintype.expect_equiv (Equiv.addRight (ψ b)) _ _ fun _ ↦ rfl
    simp only [NativeHints.deviation,hu,Finset.expect_sub_distrib,
      Finset.expect_const Finset.univ_nonempty,correlated,independentMean]
    rw [Finset.expect_comm]
  simp only [error,he]
  refine (Finset.expect_le_expect fun s _ ↦ Finset.abs_expect_le _ _).trans ?_
  rw [Finset.expect_comm]
  exact Finset.expect_le Finset.univ_nonempty fun b _ ↦ hf b

theorem approx_cost (hs : Wide) (ψ : im → im) (Y : MapX) (F : Scores) {η : ℝ}
    (h : Approx F Budget η) :
    error k ψ (fun T z ↦ F (Y T z)) ≤ η + η + cost := by
  obtain ⟨I,hI,p,B,hp,ht,hr,hu,he⟩ := h
  let L := fun i T z ↦ B i (Y T z)
  let M' := fun T z s ↦ ∑ i, p i * L i T z s
  refine (difference_bound k ψ _ M').trans
    (add_le_add (approx_bound k ψ _ (fun _ _ _ ↦ he _ _)) ?_)
  exact blend_bound k ψ p L hp ht (fun i ↦ rank_cost k hs _ _ _ (hr i) (hu i))

theorem robust_cost (hs : Wide) (ψ : im → im) (Y : MapX) (F : Scores) {η : ℝ}
    (h : Robust F Budget η) :
    error k ψ (fun T z ↦ F (Y T z)) ≤ cost + cost + (η + η + cost) := by
  obtain ⟨B,hb,he⟩ := h
  refine (difference_bound k ψ _ (fun T z ↦ B (Y T z))).trans (add_le_add ?_
    (approx_cost k hs _ _ _ hb))
  exact sparse_bound k hs _ _ (fun T z ↦ he (Y T z))

/-! ## A shared comparison for real response functions -/

section

open NativeCube (depend lift_bound)

/-- The map may depend on all projection rows and on the reported image. -/
def Accurate (h : ℕ) (F : Scores) (α : ℝ) :=
  ∀ Y : MapX, error k (lowBits k h) (fun T z ↦ F (Y T z)) ≤ α

/-- It suffices to check the maps arising in the compressed experiment.
The other sampler coins and the translation are fixed here. -/
def Simulated (h : ℕ) (F : Scores) (α : ℝ) :=
  ∀ hk c x e (w : HelperEntropy.Observation k),
    error k (lowBits k h) (fun T z ↦ F (simulate k hk c x T e z + w)) ≤ α

theorem Accurate.simulated {h : ℕ} {F : Scores} {α : ℝ} (hf : Accurate k h F α) :
    Simulated k h F α :=
  fun _ _ _ _ _ ↦ hf _

theorem test_simulated (hk : ScaleOK) {h : ℕ} (hh : Enough k h) {ε α : ℝ}
    (hu : Transfer k hk a ε) (d : Family) (hd : ∀ s, Mixture S (d s) a)
    (hD : Simulated k h (pay k d) α) (t : Ks) :
    (𝔼 s, |observe k (d s) s t - NativeBias.benchmark k hk (stamp g pub t) (d s)|) ≤
      ε + Price + α := by
  let w := stamp g pub t
  have ha : (𝔼 s, |depend k h hk w d s - NativeBias.benchmark k hk w (d s)|) ≤ α := by
    simp_rw [depend,NativeBias.independent_formula k hk _ w d]
    refine mean_uniform k _ _ fun c ↦ mean_law k _ _ _ fun x ↦ mean_law k _ _ _ fun e ↦ ?_
    exact hD hk c x e w
  have hm := Finset.expect_le Finset.univ_nonempty (fun s _ ↦ hu s w (d s) (hd s))
  have hl := Finset.expect_le Finset.univ_nonempty (fun s _ ↦ lift_bound k _ hk hh w d s)
  refine le_trans ?_ (add_le_add (add_le_add hm hl) ha)
  rw [← Finset.expect_add_distrib,← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro s _
  rw [as_message,abs_sub_comm (depend k h hk w d s)]
  exact (abs_sub_le _ _ _).trans (add_le_add (abs_sub_le _ _ _) le_rfl)

theorem family_simulated (hl : Hard dimension) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (h : ℕ), Enough i h → ∀ d : Bits (dimension i) → ViewObserver i,
        (∀ s, Mixture (StoredParity.Circuit.wires i) (d s) (P.eval i)) →
        ∀ α, Simulated i h (pay i d) α → ∀ t, NativeProtocol.gap i d t ≤ ε i + α := by
  obtain ⟨ε,he,h⟩ := NativeBias.transfer hl P
  obtain ⟨δ,hδ,hu⟩ := NativeSpan.uniform_labels hl P
  have hn := negligible_ofReal_add he DiscreteGaussianTail.half_pow_negligible
  have ht := negligible_ofReal_add he HelperEntropy.charge_small
  refine ⟨_,negligible_ofReal_add ht (negligible_ofReal_add hn hδ),?_⟩
  filter_upwards [h,hu,smaller,NativeBias.capacity] with i hi ha hk hc
  intro m hb d hd α hf t
  have hz := Finset.expect_le Finset.univ_nonempty fun s _ ↦
    NativeBias.fixed_gap i hk hc (hi hk) (d s) (hd s) t (ha _ (hd s) t)
  rw [add_right_comm]
  refine le_trans ?_ (add_le_add (test_simulated i hk hb (hi hk) d hd hf t) hz)
  rw [← Finset.expect_add_distrib]
  exact Finset.expect_le_expect fun _ _ ↦ abs_sub_le _ _ _

theorem test_gap (hk : ScaleOK) {h : ℕ} (hh : Enough k h) {ε α : ℝ}
    (hu : Transfer k hk a ε) (d : Family) (hd : ∀ s, Mixture S (d s) a)
    (hD : Accurate k h (pay k d) α) (t : Ks) :
    (𝔼 s, |observe k (d s) s t - NativeBias.benchmark k hk (stamp g pub t) (d s)|) ≤
      ε + Price + α := by
  exact test_simulated k hk hh hu d hd (Accurate.simulated k hD) t

theorem family_bound (hl : Hard dimension) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (h : ℕ), Enough i h → ∀ d : Bits (dimension i) → ViewObserver i,
        (∀ s, Mixture (StoredParity.Circuit.wires i) (d s) (P.eval i)) →
        ∀ α, Accurate i h (pay i d) α → ∀ t, NativeProtocol.gap i d t ≤ ε i + α := by
  obtain ⟨ε,he,h⟩ := family_simulated hl P
  refine ⟨ε,he,?_⟩
  filter_upwards [h] with i hi
  exact fun b hb d hd α hf ↦ hi b hb d hd α (Accurate.simulated i hf)

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeHybrid
