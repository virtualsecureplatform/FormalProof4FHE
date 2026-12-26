import FormalProof4FHE.LWE.GSWOneCircularNativeOracleGates
import FormalProof4FHE.LWE.GSWOneCircularNativeRoundsBudget

/-! # Replacing one control after an arbitrary adaptive history -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeOracle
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
open IntervalCover.Circuit.Gates.Decode (queryPoly unpack)
variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "O" => StoredParity.Circuit.View k
local notation "S" => StoredParity.Circuit.wires k
local notation "pub" => publicSamples k
local notation "g" => native k

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank difference)

open Mini.Remix.Roll.Wet (supported)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (message gadgetBlock)

open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow signal_product at_level)
local notation "Blocks" => Finset (Fin (dimension k))

open Affine.Digits
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (at_public Index)

local notation "pkey" => Blocks × Blocks
local notation "offer" => ViewObserver k

local notation "history" => O → Blocks

def SafeMessages (m : ℕ) (δ : ℝ) :=
  ∀ (L : Type) [Fintype L], 2 * Fintype.card L ≤ NativeHints.budget k →
    ∀ (a : Ks → L) (u v : L → Ks) (d : L → offer),
    (∀ l, Mixture S (d l) m) →
    (𝔼 s, |observe k (d (a s)) s (u (a s)) - observe k (d (a s)) s (v (a s))|) ≤ δ

theorem history_fit {b : ℕ} (hb : reserve k + b ≤ N)
    (L : Type) [Fintype L] (hc : Fintype.card L ≤ 2^b) :
    2 * Fintype.card L ≤ NativeHints.budget k := by
  refine (Nat.mul_le_mul_left _ hc).trans ?_
  rw [← pow_succ',NativeHints.budget]
  apply Nat.pow_le_pow_right (by decide)
  unfold remaining reserve at *
  omega

noncomputable def requestValue (p q : history) (d : offer) (s : Ks) (F : Ks → Obs) :=
  Pr[= true | answer k p q d s (marked k s (F s))].toReal

theorem next_value (p q : history) (d : offer) (s : Ks) (F : Ks → Obs) :
    requestValue k p q d s F =
      observe k (combined k (unopened k (p (marked k s (F s)))) d
        (marked k (disclosed k F p s) (F s))) s (disclosed k F q s) := by
  rw [requestValue,answer,observed,disclosed]
  change _ = observe k (combined k _ _ (shadow k _ _ _)) _ _
  rw [shadow_rest]
  rfl

theorem next_bound {m : ℕ} {δ : ℝ} (hm : SafeMessages k m δ) (F : Ks → Obs)
    {b : ℕ} (hb : reserve k + b ≤ N) (p q : history) (hp : Step k p q)
    (he : Encoded k F p q b) (d : offer) (hd : Mixture S d m) :
    (𝔼 s, |requestValue k p q d s F - requestValue k p (fun _ ↦ ∅) d s F|) ≤ δ := by
  obtain ⟨L,inst,hc,a,v,u,w,h⟩ := he
  have hL := history_fit k hb L hc
  let base := fun i : L ↦ marked k (u i) (v i)
  let D := fun i ↦ combined k (unopened k (p (base i))) d (base i)
  have hD : ∀ i, Mixture S (D i) m := fun _ ↦ (combined_small k _ d hd).1 _
  refine le_trans (le_of_eq ?_) (hm L hL a w (fun _ ↦ blank k) D hD)
  apply Finset.expect_congr rfl
  intro s _
  have hx : p (base (a s)) = p (marked k s (F s)) := by
    dsimp only [base]
    rw [← (h s).1,← (h s).2.1]
    exact congrArg Prod.fst (shadow_stable k _ hp.1 s (F s))
  have hz : disclosed k F (fun _ ↦ ∅) s = blank k := by
    funext i
    simp [disclosed,restrict,blank]
  rw [next_value,next_value,hz]
  unfold D
  rw [hx]
  simp only [base,← (h s).1,← (h s).2.1,← (h s).2.2]

noncomputable def simulated (hk : atRoot k ≤ k) (p q : history) (d : offer) (s : Ks) :=
  Extrapolate.score (compressedView k hk s (stamp g pub s)) (answer k p q d s)

theorem simulated_eq (hk : atRoot k ≤ k) (p q : history) (d : offer) (s : Ks) :
    simulated k hk p q d s = expectation (draw k hk) (requestValue k p q d s) := by
  simp only [simulated,Extrapolate.score,compressedView,map_eq_bind_pure_comp,Function.comp_def,
    bind_assoc,PartialSearch.event,expectation_pure]
  rfl

theorem simulated_bound {m : ℕ} {δ : ℝ} (hm : SafeMessages k m δ) (hk : atRoot k ≤ k)
    (p : ℕ → history) (t : ℕ) (hp : Schedule k p t) (ht : reserve k + bits k + t ≤ N)
    (j : ℕ) (hj : j < t) (d : offer) (hd : Mixture S d m) :
    (𝔼 s, |simulated k hk (p j) (p (j+1)) d s -
      simulated k hk (p j) (fun _ ↦ ∅) d s|) ≤ δ := by
  simp only [simulated_eq]
  refine (Finset.expect_le_expect fun _ _ ↦ abs_average _ _ _).trans ?_
  rw [← HelperEntropy.exchange]
  conv_rhs => rw [← expectation_const (draw k hk) δ]
  apply supported
  intro F hF
  exact next_bound k hm F (by omega) _ _ (hp.2 _ hj)
    (history_size k F (draw_short k hk F hF) p t hp j hj) d hd

/-! ## A uniform bound for each request in the original experiment -/

theorem prior (p q : history) (h : Step k p q) (d : offer) (s : Ks) :
    hybrid k p d s = observe k (answer k p (fun _ ↦ ∅) d s) s s := by
  have e := replay_law k _ h.1 (fun _ ↦ ∅) d s
  simpa only [Finset.union_empty,Function.comp_def,states] using! e

theorem later (p q : history) (h : Step k p q) (d : offer) (s : Ks) :
    hybrid k q d s = observe k (answer k p q d s) s s := by
  have e := replay_law k _ h.1 Prod.snd d s
  have hu : ((fun z : pkey ↦ z.1 ∪ z.2) ∘ states k p q) = q := by
    funext x
    exact Finset.union_eq_right.mpr (h.2.1 x)
  rw [hu] at e
  exact e

theorem start (p : history) (h : ∀ x, p x = ∅) (d : offer) (s : Ks) :
    hybrid k p d s = observe k d s (blank k) := by
  have he : restrict k ∅ s = blank k := by funext i; simp [restrict,blank]
  simp only [hybrid,marked_score]
  rw [sum_mean]
  apply congrArg (expectation _)
  funext X
  simp [gate_score,h,he]

def SmallSchedule (p : ℕ → history) (t m : ℕ) :=
  Schedule k p t ∧ ∀ j ≤ t, Computable k (p j) m

theorem step_bound {P B : Polynomial ℕ} {ε δ : ℝ}
    (hk : atRoot k ≤ k) (hu : NativeRounds.Transfer k hk ((cost B + P).eval k) ε)
    (hm : SafeMessages k (P.eval k) δ) (p : ℕ → history) (t : ℕ)
    (hp : SmallSchedule k p t (B.eval k)) (ht : reserve k + bits k + t ≤ N)
    (j : ℕ) (hj : j < t) (d : offer) (hd : Mixture S d (P.eval k)) :
    (𝔼 s, |hybrid k (p (j+1)) d s - hybrid k (p j) d s|) ≤ ε + ε + δ := by
  have ht' := hp.1.2 _ hj
  have hp' := hp.2 j hj.le
  have hq' := hp.2 (j+1) hj
  let z := fun s : Ks ↦ stamp g pub s
  have ha := hu z (answer k (p j) (p (j+1)) d) (answer_size k hp' hq' hd)
  have hz := hu z (answer k (p j) (fun _ ↦ ∅) d)
    (answer_size k hp' (vacant_size k _) hd)
  have hsim := simulated_bound k hm hk p t hp.1 ht j hj d hd
  refine le_trans ?_ (add_le_add (add_le_add ha hz) hsim)
  rw [← Finset.expect_add_distrib,← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro s _
  rw [later k _ _ ht',prior k _ _ ht',as_message,as_message]
  exact four_terms _ _ _ _

noncomputable def changeAt (p : history) (d : offer) :=
  𝔼 s, |hybrid k p d s - observe k d s (blank k)|

theorem telescope (p : ℕ → history) (d : offer) (t : ℕ) (η : ℝ)
    (h : ∀ x, p 0 x = ∅)
    (hm : ∀ j < t, (𝔼 s, |hybrid k (p (j+1)) d s - hybrid k (p j) d s|) ≤ η) :
    changeAt k (p t) d ≤ (t : ℝ) * η := by
  induction t with
  | zero => simp [changeAt,start k _ h]
  | succ t ih =>
    rw [Nat.cast_succ,add_comm (t : ℝ) 1,add_mul,one_mul]
    refine le_trans ?_ (add_le_add (hm t (Nat.lt_succ_self t))
      (ih (fun j hj ↦ hm j (by omega))))
    rw [changeAt,changeAt,← Finset.expect_add_distrib]
    exact Finset.expect_le_expect fun _ _ ↦ abs_sub_le _ _ _

end FormalProof4FHE.LWE.GSWOneCircular.NativeOracle
