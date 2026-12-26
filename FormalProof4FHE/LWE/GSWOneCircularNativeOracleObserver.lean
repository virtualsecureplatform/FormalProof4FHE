import FormalProof4FHE.LWE.GSWOneCircularNativeOracleHybrid

/-! # Security for an adaptively chosen prefix of fresh self-key controls -/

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
local notation "M" => count k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "O" => StoredParity.Circuit.View k
local notation "pub" => publicSamples k
local notation "g" => native k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank difference)

open Mini.Remix.Roll.Wet (supported)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (message gadgetBlock)

open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow signal_product at_level)
local notation "Blocks" => Finset (Fin (dimension k))

open Affine.Digits
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (at_public Index)

local notation "offer" => ViewObserver k

local notation "raw" => Tangent.Twin.fixed (fresh k) (count k)
local notation "history" => O → Blocks

theorem prefix_bound (hl : Hard dimension) (P B : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ p : ℕ → StoredParity.Circuit.View i → Finset (Fin (dimension i)),
        ∀ t, SmallSchedule i p t (B.eval i) → reserve i + bits i + t ≤ dimension i →
        ∀ d : ViewObserver i, Mixture (StoredParity.Circuit.wires i) d (P.eval i) →
        changeAt i (p t) d ≤ (t : ℝ) * ε i := by
  obtain ⟨ε,he,hu⟩ := NativeAux.transfer hl (cost B + P)
  obtain ⟨δ,hδ,hm⟩ := fresh_messages hl P
  refine ⟨_,negligible_ofReal_add (negligible_ofReal_add he he) hδ,?_⟩
  filter_upwards [smaller,hu,hm] with i hi ht ha
  intro p t hp hb d hd
  exact telescope i p d t _ hp.1.1 (fun j hj ↦
    step_bound i hi (ht hi) ha p t hp hb j hj d hd)

def Ready (p : history) (b : ℕ) :=
  ∃ (path : ℕ → history) (t : ℕ), path t = p ∧
    SmallSchedule k path t b ∧ reserve k + bits k + t ≤ N

theorem prefix_secure (hl : Hard dimension) (P B : Polynomial ℕ)
    (p : ∀ i, StoredParity.Circuit.View i → Finset (Fin (dimension i)))
    (d : ∀ i, ViewObserver i) (hd : Small d P) (hp : ∀ᶠ i in atTop, Ready i (p i) (B.eval i)) :
    negligible (fun i ↦ ENNReal.ofReal (changeAt i (p i) (d i))) := by
  obtain ⟨ε,he,hu⟩ := prefix_bound hl P B
  let K : Polynomial ℕ := 2 * (Polynomial.X + 1)^5
  refine negligible_of_eventuallyLE ?_ (negligible_polynomial_mul he K)
  filter_upwards [hu,hp] with i hi hp'
  obtain ⟨path,t,ht,hs,hc⟩ := hp'
  rw [← ht]
  refine (ENNReal.ofReal_le_ofReal (hi path t hs hc _ (hd i))).trans ?_
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have hx : K.eval i = dimension i := by rw [dim_formula]; simp [K]
  rw [hx]
  exact_mod_cast show t ≤ dimension i by omega

theorem nested (T U : Blocks) (h : T ⊆ U) (X Y : Obs) :
    NativeAux.combine k (unopened k T) (save X)
      (NativeAux.combine k (unopened k U) (save X) (save Y)) =
        NativeAux.combine k (unopened k U) (save X) (save Y) := by
  have hc (j : Fin M) (hj : unopened k T j = false) : unopened k U j = false := by
    unfold unopened at *
    cases e : owner k j with
    | none => rfl
    | some i =>
      have hi : i ∈ T := by simpa [e] using hj
      simp [h hi]
  simp only [NativeAux.combine,unpack,readView_storeTranscript]
  apply congrArg (storeTranscript g)
  apply Prod.ext
  · ext i j
    cases hj : unopened k T j
    · simp [Splice.select,hj,hc j hj]
    simp [Splice.select,hj]
  funext j
  cases hj : unopened k T j
  · simp [Splice.select,hj,hc j hj]
  simp [Splice.select,hj]

theorem last_stable (p q : history) (h : Step k p q) : Stable k (states k q q) := by
  intro X Y
  have ht := h.1 X (Splice.select k (unopened k (q (save X))) Y X)
  have he : save (Splice.select k (unopened k (q (save X))) Y X) =
      NativeAux.combine k (unopened k (q (save X))) (save X) (save Y) := by
    simp only [NativeAux.combine,unpack,readView_storeTranscript]
  rw [he] at ht
  have hz := congrArg Prod.snd ht
  change q (NativeAux.combine k (unopened k (p (save X))) (save X) _) = q (save X) at hz
  rw [nested k _ _ (h.2.1 _)] at hz
  simp only [states,hz]

theorem stable_schedule (p : ℕ → history) (t : ℕ) (hs : Schedule k p t) :
    Stable k (states k (p t) (p t)) := by
  cases t with
  | zero =>
    intro X Y
    simp [states,hs.1]
  | succ t => exact last_stable k _ _ (hs.2 t (Nat.lt_succ_self _))

/-! ## Security of the original stored key with adaptive control access -/

/-- The public rows are always available. Replacing the unopened
controls has no effect on the final conditional acceptance probability. -/
def ReadsOnly (p : history) (d : offer) :=
  ∀ X Y : Obs,
    Pr[= true | d (NativeAux.combine k (unopened k (p (save X))) (save X) (save Y))] =
      Pr[= true | d (save X)]

theorem shadow_test (p : history) (h : Stable k (states k p p)) (T : Blocks) (s : Ks)
    (X : Obs) : p (shadow k T s X) = T ↔ p (marked k s X) = T := by
  rw [shadow_eq]
  simpa only [states,Prod.mk.injEq,and_self,marked] using
    stable_iff k _ h (T,T) (X + stamp g pub s) X

theorem hybrid_eq (p : history) (h : Stable k (states k p p)) (d : offer) (s : Ks) :
    hybrid k p d s =
      expectation (raw s) (fun X ↦
        Pr[= true | d (shadow k (p (marked k s X)) s X)].toReal) := by
  simp only [hybrid,marked_score]
  rw [sum_mean]
  apply congrArg (expectation _)
  funext X
  rw [Finset.sum_eq_single (p (marked k s X))]
  · rw [gate_score]
    exact ite_eq_left ((shadow_test k _ h _ _ _).mpr rfl)
  · intro T _ hT
    rw [gate_score]
    exact ite_eq_right (fun hz ↦ hT ((shadow_test k _ h T s X).mp hz).symm)
  simp

theorem reads_eq (p : history) (h : Stable k (states k p p)) (d : offer)
    (hr : ReadsOnly k p d) (s : Ks) :
    hybrid k p d s = observe k d s s := by
  rw [hybrid_eq k p h,marked_score]
  apply congrArg (expectation _)
  funext X
  rw [shadow_eq,marked,hr]

noncomputable def residual (p : history) (d : offer) :=
  |𝔼 s, (observe k d s s - hybrid k p d s)|

theorem advantage_residual (p : history) (d : offer) :
    |advantage g N pub (fresh k) d - residual k p d| ≤ changeAt k p d := by
  rw [advantage_eq,residual]
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [← Finset.expect_sub_distrib]
  simp only [sub_sub_sub_cancel_left]
  exact Finset.abs_expect_le _ _

theorem adaptive_secure (hl : Hard dimension) (P B : Polynomial ℕ)
    (p : ∀ i, StoredParity.Circuit.View i → Finset (Fin (dimension i)))
    (d : ∀ i, ViewObserver i) (hd : Small d P)
    (h : ∀ᶠ i in atTop, Ready i (p i) (B.eval i) ∧ ReadsOnly i (p i) (d i)) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (d i))) := by
  refine negligible_of_eventuallyLE ?_ (prefix_secure hl P B p d hd (h.mono fun _ hp ↦ hp.1))
  filter_upwards [h] with i hi
  obtain ⟨⟨path,t,he,hs,_⟩,hr⟩ := hi
  have hh := stable_schedule i path t hs.1
  rw [he] at hh
  simp only [changeAt,reads_eq i _ hh _ hr]
  exact ENNReal.ofReal_le_ofReal (actual_le i (d i))

theorem iff_residual (hl : Hard dimension) (P B : Polynomial ℕ)
    (p : ∀ i, StoredParity.Circuit.View i → Finset (Fin (dimension i)))
    (hp : ∀ᶠ i in atTop, Ready i (p i) (B.eval i)) (d : ∀ i, ViewObserver i) (hd : Small d P) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (d i))) ↔
    negligible (fun i ↦ ENNReal.ofReal (residual i (p i) (d i))) := by
  have he := prefix_secure hl P B p d hd hp
  constructor
  · intro h
    refine negligible_of_le ?_ (negligible_ofReal_add h he)
    intro i
    apply ENNReal.ofReal_le_ofReal
    linarith [(abs_le.mp (advantage_residual i (p i) (d i))).1]
  intro h
  refine negligible_of_le ?_ (negligible_ofReal_add h he)
  intro i
  apply ENNReal.ofReal_le_ofReal
  linarith [(abs_le.mp (advantage_residual i (p i) (d i))).2]

theorem circular_iff_residual (hl : Hard dimension) (B : Polynomial ℕ)
    (p : ∀ i, StoredParity.Circuit.View i → Finset (Fin (dimension i)))
    (hp : ∀ᶠ i in atTop, Ready i (p i) (B.eval i)) :
    Circular ↔ ∀ (P : Polynomial ℕ) (d : ∀ i, ViewObserver i), Small d P →
      negligible (fun i ↦ ENNReal.ofReal (residual i (p i) (d i))) :=
  ⟨fun h P d hd ↦ (iff_residual hl P B p hp d hd).mp (h P d hd),
   fun h P d hd ↦ (iff_residual hl P B p hp d hd).mpr (h P d hd)⟩

end FormalProof4FHE.LWE.GSWOneCircular.NativeOracle
