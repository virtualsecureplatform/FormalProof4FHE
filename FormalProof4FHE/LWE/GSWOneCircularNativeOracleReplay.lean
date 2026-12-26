import FormalProof4FHE.LWE.GSWOneCircularNativeOracleControl

/-! # Replacing the next answer by a fresh draw with the same secret -/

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
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "im" => HelperEntropy.Image k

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

local notation "raw" => Tangent.Twin.fixed (fresh k) (count k)
local notation "history" => O → Blocks
local notation "choice" => O → pkey

/-- Only the controls in the selected set carry self-key messages. -/
noncomputable def hybrid (p : history) (d : offer) (s : Ks) :=
  ∑ T, observe k (gate k p T d) s (restrict k T s)

theorem refine_sum (f : choice) (u : pkey → Blocks) (d : offer) (s : Ks) :
    hybrid k (u ∘ f) d s = ∑ z, observe k (gate k f z d) s (restrict k (u z) s) := by
  rw [hybrid]
  have he (T : Blocks) : observe k (gate k (u ∘ f) T d) s (restrict k T s) =
      ∑ z, if u z = T then observe k (gate k f z d) s (restrict k T s) else 0 := by
    have hh (z : pkey) : (if u z = T then observe k (gate k f z d) s (restrict k T s) else 0) =
        expectation (raw s) (fun X ↦ if u z = T then
          Pr[= true | gate k f z d (shadow k T s X)].toReal else 0) := by
      by_cases h : u z = T
      · simp only [h,ite_true,marked_score,shadow]
      simp only [h,ite_false,expectation_const]
    simp_rw [hh]
    rw [marked_score,sum_mean]
    apply congrArg (expectation _)
    funext X
    rw [Finset.sum_eq_single (f (shadow k T s X))]
    · simp only [gate_score,Function.comp_apply,ite_true,shadow]
    · intro z _ hz
      simp [gate_score,Ne.symm hz]
    simp
  simp_rw [he]
  rw [Finset.sum_comm]
  simp

def replay (f : choice) (u : pkey → Blocks) (d : offer) (s : Ks) : offer :=
  fun x ↦ second k (combined k (unopened k (f x).1) d) s (restrict k (u (f x)) s) x

theorem replay_part (f : choice) (hf : Stable k f) (u : pkey → Blocks) (d : offer)
    (s : Ks) (z : pkey) (X : Obs) :
    Pr[= true | second k (combined k (unopened k z.1) (gate k f z d)) s
      (restrict k (u z) s) (save X)].toReal =
        if f (save X) = z then Pr[= true | replay k f u d s (save X)].toReal else 0 := by
  rw [observed,marked_score]
  simp only [combined,gate_score,marked,stable_iff k f hf z X]
  by_cases h : f (save X) = z
  · simp only [h,ite_true,replay,observed,marked_score,combined,marked]
  simp only [h,ite_false,expectation_const]

theorem replay_law (f : choice) (hf : Stable k f) (u : pkey → Blocks)
    (d : offer) (s : Ks) :
    hybrid k ((fun z : pkey ↦ z.1 ∪ u z) ∘ f) d s =
      observe k (replay k f u d s) s s := by
  rw [refine_sum,marked_score]
  have h (z : pkey) : observe k (gate k f z d) s (restrict k (z.1 ∪ u z) s) =
      expectation (raw s) (fun X ↦ if f (marked k s X) = z then
        Pr[= true | replay k f u d s (marked k s X)].toReal else 0) := by
    rw [observe_body]
    change observeBody k _ _ (signalFor k s _) = _
    rw [← restriction,signalFor,← spliced,← genuine_body,marked_score]
    apply congrArg (expectation _)
    funext X
    exact replay_part k f hf u d s z _
  simp_rw [h]
  rw [sum_mean]
  simp

/-! ## Encoding a complete adaptive history with one compressed sample -/

/-- A request may repeat an index or add one new control. -/
def Step (p q : history) :=
  Stable k (states k p q) ∧ (∀ x, p x ⊆ q x) ∧
    ∀ x, ∃ i, q x ⊆ insert i (p x)

def Schedule (p : ℕ → history) (t : ℕ) :=
  (∀ x, p 0 x = ∅) ∧ ∀ j < t, Step k (p j) (p (j+1))

def disclosed (F : Ks → Obs) (p : history) (s : Ks) : Ks :=
  restrict k (p (marked k s (F s))) s

def Encoded (F : Ks → Obs) (p q : history) (b : ℕ) :=
  ∃ (L : Type) (_ : Fintype L), Fintype.card L ≤ 2^b ∧
    ∃ (a : Ks → L) (v : L → Obs) (u w : L → Ks), ∀ s,
      F s = v (a s) ∧ disclosed k F p s = u (a s) ∧ disclosed k F q s = w (a s)

theorem initial (F : Ks → Obs) (hF : Short k F) (p : history) (hp : ∀ x, p x = ∅) :
    Encoded k F p p (bits k) := by
  obtain ⟨a,v,he⟩ := hF
  refine ⟨im,inferInstance,(image_card k).le,a,v,fun _ ↦ blank k,fun _ ↦ blank k,?_⟩
  intro s
  refine ⟨he s,?_⟩
  have hc : disclosed k F p s = blank k := by
    funext i
    simp [disclosed,hp,restrict,blank]
  exact ⟨hc,hc⟩

theorem extend (F : Ks → Obs) (o p q : history) (hp : Step k p q) {b : ℕ}
    (h : Encoded k F o p b) : Encoded k F p q (b + 1) := by
  obtain ⟨L,inst,hc,a,v,_,w,he⟩ := h
  choose pick hi using hp.2.2
  let y := fun l : L ↦ marked k (w l) (v l)
  have hy (s : Ks) : y (a s) = shadow k (p (marked k s (F s))) s (F s) := by
    unfold y
    rw [← (he s).2.2,← (he s).1]
    rfl
  let u := fun z : L × Bool ↦ restrict k (q (y z.1))
    (Function.update (w z.1) (pick (y z.1)) z.2)
  refine ⟨L × Bool,inferInstance,?_,fun s ↦ (a s,s (pick (y (a s)))),fun z ↦ v z.1,
    fun z ↦ w z.1,u,?_⟩
  · rw [Fintype.card_prod,Fintype.card_bool,pow_succ]
    exact Nat.mul_le_mul_right _ hc
  intro s
  refine ⟨(he s).1,(he s).2.2,?_⟩
  have hs : states k p q (y (a s)) = states k p q (marked k s (F s)) := by
    rw [hy]
    exact shadow_stable k _ hp.1 s (F s)
  have h1 : p (y (a s)) = p (marked k s (F s)) := congrArg Prod.fst hs
  have h2 : q (y (a s)) = q (marked k s (F s)) := congrArg Prod.snd hs
  funext i
  simp only [u,← (he s).2.2,disclosed,← h1,← h2,restrict]
  by_cases hm : i ∈ q (y (a s))
  · rcases Finset.mem_insert.mp (hi _ hm) with rfl|ho
    · simp
    by_cases hn : i = pick (y (a s))
    · subst i
      simp
    simp [Function.update_of_ne hn,restrict,ho]
  simp [hm]

theorem history_size (F : Ks → Obs) (hF : Short k F) (p : ℕ → history) (t : ℕ)
    (hp : Schedule k p t) (j : ℕ) (hj : j < t) :
    Encoded k F (p j) (p (j+1)) (bits k + (j+1)) := by
  induction j with
  | zero =>
    rw [← Nat.add_assoc,Nat.add_zero]
    exact extend k F (p 0) _ _ (hp.2 0 hj) (initial k F hF _ hp.1)
  | succ j ih =>
    rw [← Nat.add_assoc]
    exact extend k F (p j) _ _ (hp.2 _ hj) (ih (by omega))

end FormalProof4FHE.LWE.GSWOneCircular.NativeOracle
