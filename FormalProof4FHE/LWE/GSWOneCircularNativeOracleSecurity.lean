import FormalProof4FHE.LWE.GSWOneCircularNativeOracleObserver
import FormalProof4FHE.LWE.GSWOneCircularNativeRoundsRead

/-! # Using the disclosed bits to describe the unopened controls -/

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

def Tail (p : history) (d : offer) (b : ℕ) :=
  ∀ x, Described k (p x)ᶜ (combined k (unopened k (p x)) d x) b

theorem after_history {J : Type} [Fintype J] {m : ℕ} {δ : ℝ}
    (hm : NativeRounds.Comparison k m δ) {r b : ℕ}
    (hr : Fintype.card J ≤ 2^r) (hb : reserve k + (r+b) ≤ N)
    (a : Ks → J) (T : J → Blocks) (w : J → Ks) (d : J → offer)
    (hw : ∀ s, record k (T (a s)) s = record k (T (a s)) (w (a s)))
    (hd : ∀ j, Mixture S (d j) m) (ht : ∀ j, Described k (T j) (d j) b) :
    (𝔼 s, difference k (d (a s)) s s) ≤ penalty k + δ := by
  unfold Described at ht
  choose L inst hc u A v h using ht
  let _ : ∀ j, Fintype (L j) := inst
  have hL : 2 * Fintype.card (Σ j, L j) ≤ NativeHints.budget k := by
    apply history_fit k hb
    rw [Fintype.card_sigma,pow_add]
    refine le_trans (Finset.sum_le_sum fun j _ ↦ hc j) ?_
    rw [Finset.sum_const,Finset.card_univ,smul_eq_mul]
    exact Nat.mul_le_mul_right _ hr
  let index := fun s ↦ (⟨a s,u (a s) s⟩ : Σ j, L j)
  let B := fun j ↦ (gadgetBlock k * linear k (T j) (record k (T j) (w j))).transpose
  have ht := hm _ hL index (fun z ↦ B z.1 + A z.1 z.2) (fun z ↦ v z.1 z.2)
    (fun z ↦ d z.1) (fun z ↦ hd z.1)
  refine le_trans ?_ (add_le_add le_rfl ht)
  conv_rhs => lhs; rw [← Finset.expect_const (s := Finset.univ (α := Ks))
    Finset.univ_nonempty (penalty k)]
  rw [← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro s _
  refine (abs_sub_le _ _ _).trans (add_le_add ?_ le_rfl)
  have ha := erase_lower k (d (a s)) (T (a s)) s
  rw [effect_congr k _ s _ _ _ (h (a s) s),body,proxy,mulVec_mulVec,hw s] at ha
  simp only [index,B,vecMul_add,vecMul_transpose,add_assoc]
  exact ha

theorem finish_history (F : Ks → Obs) (hF : Short k F) (p : ℕ → history)
    (t : ℕ) (hp : Schedule k p t) :
    Encoded k F (p t) (p t) (bits k + t) := by
  cases t with
  | zero => exact initial k F hF _ hp.1
  | succ t =>
    obtain ⟨L,inst,hc,a,v,_,w,h⟩ := history_size k F hF p _ hp t (Nat.lt_succ_self t)
    exact ⟨L,inst,hc,a,v,w,w,fun s ↦ ⟨(h s).1,(h s).2.2,(h s).2.2⟩⟩

theorem tail_bound {m : ℕ} {δ : ℝ} (hm : NativeRounds.Comparison k m δ)
    {r b : ℕ} (hb : reserve k + (r+b) ≤ N) (F : Ks → Obs) (p : history)
    (hp : Stable k (states k p p)) (he : Encoded k F p p r)
    (d : offer) (hd : Mixture S d m) (ht : Tail k p d b) :
    (𝔼 s, difference k
      (combined k (unopened k (p (marked k s (F s)))) d (marked k s (F s))) s s)
        ≤ penalty k + δ := by
  obtain ⟨L,inst,hc,a,v,u,_,h⟩ := he
  let y := fun l ↦ marked k (u l) (v l)
  let T := fun l ↦ (p (y l))ᶜ
  let D := fun l ↦ combined k (unopened k (p (y l))) d (y l)
  have hy (s : Ks) : y (a s) = shadow k (p (marked k s (F s))) s (F s) := by
    unfold y
    rw [← (h s).1,← (h s).2.1]
    rfl
  have hu (s : Ks) : p (y (a s)) = p (marked k s (F s)) := by
    rw [hy]
    exact congrArg Prod.fst (shadow_stable k _ hp s (F s))
  have hw (s : Ks) : record k (T (a s)) s = record k (T (a s)) (u (a s)) := by
    funext i
    have hi : i.val ∈ p (marked k s (F s)) := by simpa [T,hu] using i.property
    simp [record,← (h s).2.1,disclosed,restrict,hi]
  have hD : ∀ i, Mixture S (D i) m := fun _ ↦ (combined_small k _ d hd).1 _
  refine le_trans (le_of_eq ?_) (after_history k hm hc hb a T u D hw hD (fun l ↦ ht (y l)))
  apply Finset.expect_congr rfl
  intro s _
  unfold D
  rw [hu,hy,shadow_rest]

/-! ## Replacing every unopened control in one final comparison -/

theorem full_value (p : history) (hp : Stable k (states k p p)) (d : offer) (s : Ks) :
    observe k d s s = observe k (answer k p (fun _ ↦ Finset.univ) d s) s s := by
  have h := replay_law k _ hp (fun _ ↦ Finset.univ) d s
  have ht : ((fun z : pkey ↦ z.1 ∪ Finset.univ) ∘ states k p p) =
      fun _ ↦ Finset.univ := by funext x; simp
  rw [ht] at h
  have he : restrict k Finset.univ s = s := by funext i; simp [restrict]
  have hm : hybrid k (fun _ ↦ Finset.univ) d s = observe k d s s := by
    simp only [hybrid,marked_score]
    rw [sum_mean]
    apply congrArg (expectation _)
    funext X
    simp [gate_score,he]
  rw [hm] at h
  exact h

theorem empty_value (p : history) (hp : Stable k (states k p p)) (d : offer) (s : Ks) :
    hybrid k p d s = observe k (answer k p (fun _ ↦ ∅) d s) s s := by
  have h := replay_law k _ hp (fun _ ↦ ∅) d s
  simpa only [Finset.union_empty,Function.comp_def,states] using! h

theorem tail_simulated {m : ℕ} {δ : ℝ} (hm : NativeRounds.Comparison k m δ)
    (hk : atRoot k ≤ k) (p : ℕ → history) (t b : ℕ)
    (hs : Schedule k p t) (hb : reserve k + (bits k + t + b) ≤ N)
    (d : offer) (hd : Mixture S d m) (ht : Tail k (p t) d b) :
    (𝔼 s, |simulated k hk (p t) (fun _ ↦ Finset.univ) d s -
      simulated k hk (p t) (fun _ ↦ ∅) d s|) ≤ penalty k + δ := by
  simp only [simulated_eq]
  refine (Finset.expect_le_expect fun _ _ ↦ abs_average _ _ _).trans ?_
  rw [← HelperEntropy.exchange]
  conv_rhs => rw [← expectation_const (draw k hk) (penalty k + δ)]
  apply supported
  intro F hF
  have he := finish_history k F (draw_short k hk F hF) p t hs
  refine le_trans (le_of_eq ?_) (tail_bound k hm hb F _ (stable_schedule k p t hs) he d hd ht)
  apply Finset.expect_congr rfl
  intro s _
  have h0 : restrict k ∅ s = blank k := by funext i; simp [restrict,blank]
  have h1 : restrict k Finset.univ s = s := by funext i; simp [restrict]
  simp only [requestValue,answer,observed,h0,h1]
  rfl

theorem tail_comparison {P B : Polynomial ℕ} {ε δ : ℝ}
    (hk : atRoot k ≤ k) (hu : NativeRounds.Transfer k hk ((cost B + P).eval k) ε)
    (hm : NativeRounds.Comparison k (P.eval k) δ) (p : ℕ → history) (t b : ℕ)
    (hs : SmallSchedule k p t (B.eval k)) (hb : reserve k + (bits k + t + b) ≤ N)
    (d : offer) (hd : Mixture S d (P.eval k)) (ht : Tail k (p t) d b) :
    (𝔼 s, |observe k d s s - hybrid k (p t) d s|) ≤ ε + ε + (penalty k + δ) := by
  have hp := hs.2 t le_rfl
  have hst := stable_schedule k p t hs.1
  have hq : Computable k (fun _ ↦ Finset.univ) (B.eval k) := fun j ↦
    (Builds.constant S _).budget (Nat.zero_le _)
  let z := fun s : Ks ↦ stamp g pub s
  have ha := hu z (answer k (p t) (fun _ ↦ Finset.univ) d) (answer_size k hp hq hd)
  have hz := hu z (answer k (p t) (fun _ ↦ ∅) d)
    (answer_size k hp (vacant_size k _) hd)
  have hsim := tail_simulated k hm hk p t b hs.1 hb d hd ht
  refine le_trans ?_ (add_le_add (add_le_add ha hz) hsim)
  rw [← Finset.expect_add_distrib,← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro s _
  rw [full_value k _ hst d,empty_value k _ hst d,as_message,as_message]
  exact four_terms _ _ _ _

/-! ## Adaptive controls with further linear observations of the complete stored key -/

def Access (p : history) (d : offer) (m : ℕ) :=
  ∃ (path : ℕ → history) (t b : ℕ), path t = p ∧ SmallSchedule k path t m ∧
    reserve k + (bits k + t + b) ≤ N ∧ Tail k p d b

theorem access_ready (p : history) (d : offer) (m : ℕ) (h : Access k p d m) :
    Ready k p m := by
  obtain ⟨path,t,_,he,hs,hb,_⟩ := h
  exact ⟨path,t,he,hs,by omega⟩

theorem access_secure (hl : Hard dimension) (P B : Polynomial ℕ)
    (p : ∀ i, StoredParity.Circuit.View i → Finset (Fin (dimension i)))
    (d : ∀ i, ViewObserver i) (hd : Small d P)
    (h : ∀ᶠ i in atTop, Access i (p i) (d i) (B.eval i)) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (d i))) := by
  have hp := h.mono fun i hi ↦ access_ready i _ _ _ hi
  apply (iff_residual hl P B p hp d hd).mpr
  obtain ⟨ε,he,hu⟩ := NativeAux.transfer hl (cost B + P)
  obtain ⟨δ,hδ,hm⟩ := affine_messages hl P
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add (negligible_ofReal_add he he)
    (negligible_ofReal_add penalty_small hδ))
  filter_upwards [smaller,hu,hm,h] with i hi ht ha ho
  obtain ⟨path,t,b,heq,hs,hb,hq⟩ := ho
  rw [← heq] at hq ⊢
  exact ENNReal.ofReal_le_ofReal ((Finset.abs_expect_le _ _).trans
    (tail_comparison i hi (ht hi) ha path t b hs hb _ (hd i) hq))

def Measured (p : history) (d : offer) (m : ℕ) :=
  ∃ (path : ℕ → history) (t r : ℕ), path t = p ∧ SmallSchedule k path t m ∧
    reserve k + (bits k + t + highCount k * r) ≤ N ∧
    ∀ x, NativeRounds.FinalReads k (p x)ᶜ (combined k (unopened k (p x)) d x) r

theorem measured_access (p : history) (d : offer) (m : ℕ) (h : Measured k p d m) :
    Access k p d m := by
  obtain ⟨path,t,r,he,hs,hb,hq⟩ := h
  refine ⟨path,t,_,he,hs,hb,?_⟩
  intro x
  rcases hq x with ⟨K,hK⟩|⟨U,hU⟩
  · exact measured k _ _ K hK
  exact family_description k _ U _ hU

theorem measured_controls_secure (hl : Hard dimension) (P B : Polynomial ℕ)
    (p : ∀ i, StoredParity.Circuit.View i → Finset (Fin (dimension i)))
    (d : ∀ i, ViewObserver i) (hd : Small d P)
    (h : ∀ᶠ i in atTop, Measured i (p i) (d i) (B.eval i)) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (d i))) :=
  access_secure hl P B p d hd (h.mono fun i hi ↦ measured_access i _ _ _ hi)

end FormalProof4FHE.LWE.GSWOneCircular.NativeOracle
