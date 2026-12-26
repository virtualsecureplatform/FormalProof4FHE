import FormalProof4FHE.LWE.GSWOneCircularNativeInteriorEdges

/-! # Fresh GSW for circuits of size up to a constant times k to the power 25/2 -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeInterior
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow observe blank)
open Extrapolate (score)

open FormalProof4FHE.BlockBinary
open Mini.Remix (atRoot smaller square_bound)
open NativePublic (run)
open NativeParity (offset offset_run)
open NativeMeasure (law real_law zero_law)
open NativeHints (translated record adjust)
open NativePatch (patch stamp_offset adjusted patch_signal)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open Switch.Slice (whole)
open Switch.Slice.Partial.Graph.Gates (independent)
open Switch.Slice.Partial.Graph.Gates.Unread (Entries rows heavy uses minimum miss failure)
open Switch.Slice.Partial.Graph.Gates.Unread (loss failure_bound negligible_loss count_heavy)

/-! ## Gate bounds under the native binary LWE assumption -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "S" => StoredParity.Circuit.wires k
local notation "pub" => publicSamples k
local notation "g" => native k
local notation "realView" => GSWOneCircular.real (native k) N pub (fresh k)
local notation "idealView" => GSWOneCircular.ideal (native k) N pub
local notation "D" => dimension (atRoot k)
local notation "Cells" => Finset (Fin (dimension k))
local notation "view" => StoredParity.Circuit.View k

open NativeBlock (Price Apart Consistent shortfall)

open Switch.Slice.Partial.Graph.Gates.Unread (footprint)
open Tangent.Clique.Direct.Reorder.Block.Fixed

/-- The graph of pairs whose mask rows have been almost completely read
may depend on the observer. The color count trades the number of pairs
against the required LWE dimension. -/
def Limit (b : ℕ) :=
  ∃ m : ℕ, 0 < m ∧ b < (m*N - m*(m*D)) * minimum k

theorem block {b : ℕ} (h : Limit k b) (V : Entries N) (hv : V.card ≤ b+1) :
    ∃ A : Cells, D ≤ A.card ∧ Avoids k A V := by
  obtain ⟨m,hm,hb⟩ := h
  let _ : NeZero m := ⟨hm.ne'⟩
  have ht : 0 < minimum k := Nat.pos_of_ne_zero (fun h ↦ by simp [h] at hb)
  have he : (heavy V (minimum k)).card ≤ m*N - m*(m*D) :=
    le_of_mul_le_mul_right ((count_heavy V _).trans (hv.trans hb)) ht
  have hi : 0 < m*N - m*(m*D) := Nat.pos_of_ne_zero (fun h ↦ by rw [h,zero_mul] at hb; omega)
  exact independent (m := m) (d := D) (heavy V (minimum k)) (by omega)

def Reads (f : view → Bool) :=
  ∃ (A : Cells) (V : Entries N), D ≤ A.card ∧ Avoids k A V ∧ uses g pub f V

theorem read_of_limit {f : view → Bool} {b : ℕ} (hf : Builds S {f} b) (h : Limit k b) :
    Reads k f := by
  obtain ⟨V,hv,hr⟩ := footprint _ _ hf
  obtain ⟨A,hd,ha⟩ := block k h V hv
  exact ⟨A,V,hd,ha,hr⟩

theorem reads_bound (P : Polynomial ℕ) {δ : ℝ}
    (hp : Price k (fresh k) D ((queryPoly P).eval k) 1 δ) (hδ : 0 ≤ δ)
    (f : view → Bool) (hf : Mixture S (fun x ↦ pure (f x)) (P.eval k)) (hr : Reads k f) :
    |score realView (fun X ↦ pure (f X)) - score idealView (fun X ↦ pure (f X))| ≤ loss k + δ := by
  obtain ⟨A,V,hd,ha,hf'⟩ := hr
  have hu := bound k P hp hδ _ hf (fun _ ↦ A) (fun _ _ _ ↦ rfl)
  have hz : shortfall k D A = 0 := ite_eq_right (not_lt.mpr hd)
  simp only [hz,Finset.expect_const Finset.univ_nonempty,add_zero] at hu
  exact hu.trans (add_le_add (reading_bound k (fun _ ↦ A) V (fun _ ↦ ha) f hf') le_rfl)

theorem sparse (hl : Hard dimension) (P : Polynomial ℕ)
    (f : ∀ i, StoredParity.Circuit.View i → Bool) (hf : Circuit.Gates f P)
    (hr : ∀ᶠ i in atTop, Reads i (f i)) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (Circuit.observe f i))) := by
  obtain ⟨ε,he,h⟩ := NativeResize.pricing hl (queryPoly P) 1
  have hf' := small_pure hf
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add
    (negligible_ofReal_add negligible_loss he) (NativeFlip.zero_to_ideal hl P _ hf'))
  filter_upwards [hr,h] with i hi hi'
  rw [Polynomial.eval_one] at hi'
  apply ENNReal.ofReal_le_ofReal
  unfold advantage
  exact (abs_sub_le _ _ _).trans (add_le_add
    (reads_bound i P hi'.2 hi'.1 _ (hf' i) hi) (abs_sub_comm _ _).le)

theorem gates (hl : Hard dimension) (P : Polynomial ℕ) (d : ∀ i, ViewObserver i)
    (hd : Small d P) (h : ∀ᶠ i in atTop, Limit i (P.eval i)) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (d i))) := by
  obtain ⟨f,hf,hadv⟩ := choose_observer d hd
  refine negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal (hadv i)) (sparse hl P f hf ?_)
  filter_upwards [h] with i hi
  exact read_of_limit i (hf i) hi

end

/-! ## An explicit gate count for the fresh comparison -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "D" => dimension (atRoot k)

open NativeBlock (Price Apart Consistent shortfall)


theorem scale_bound (hk : 9 ≤ k) : D ≤ 486 * (k+1)^2 * Nat.sqrt k := by
  rw [Switch.Slice.Partial.Graph.Owners.Combined.Active.size_eq]
  have hs : 3 ≤ Nat.sqrt k := Nat.le_sqrt.mpr hk
  have he : (Nat.sqrt k)^2 ≤ k + 1 := by
    rw [sq]
    exact (Nat.le_sqrt.mp le_rfl).trans (Nat.le_succ k)
  calc
    2 * (atRoot k + 1)^5 ≤ 2 * (3 * Nat.sqrt k)^5 := by
      gcongr
      unfold atRoot
      omega
    _ = 486 * ((Nat.sqrt k)^2)^2 * Nat.sqrt k := by ring
    _ ≤ _ := by gcongr

def rate (i : ℕ) := (Nat.sqrt i / 486) * (i+1)^12

theorem enough (hk : 9 ≤ k) {b : ℕ} (h : b < rate k) : Limit k b := by
  let a := Nat.sqrt k / 486
  let m := a * (k+1)^2
  have ha : 0 < a := Nat.pos_of_ne_zero fun e ↦ by
    change b < a * (k+1)^12 at h
    rw [e,zero_mul] at h
    omega
  have h₁ : m * D ≤ (k+1)^5 := by
    have hh : a * 486 ≤ Nat.sqrt k := Nat.div_mul_le_self _ _
    have hs : Nat.sqrt k * Nat.sqrt k ≤ k+1 := (Nat.le_sqrt.mp le_rfl).trans (Nat.le_succ k)
    calc
      _ ≤ m * (486 * (k+1)^2 * Nat.sqrt k) := Nat.mul_le_mul_left _ (scale_bound k hk)
      _ = (a*486) * Nat.sqrt k * (k+1)^4 := by unfold m; ring
      _ ≤ (k+1) * (k+1)^4 :=
        Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ hh).trans hs)
      _ = _ := by ring
  have hn : N = 2*(k+1)^5 := Switch.Slice.Partial.Graph.Owners.Combined.Active.size_eq k
  have h₂ : (k+1)^5 ≤ minimum k := by
    rw [minimum,hn]
    have := Nat.le_self_pow (by decide : 5 ≠ 0) (k+1)
    omega
  refine ⟨m,by unfold m; positivity,h.trans_le ?_⟩
  calc
    rate k = m*(k+1)^5 * (k+1)^5 := by unfold rate m a; ring
    _ ≤ _ := by
      rw [← Nat.mul_sub]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) h₂

theorem rate_secure (hl : Hard dimension) (P : Polynomial ℕ)
    (d : ∀ i, ViewObserver i) (hd : Small d P) (h : ∀ᶠ i in atTop, P.eval i < rate i) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (d i))) := by
  apply gates hl P d hd
  filter_upwards [h,eventually_ge_atTop 9] with i hi hi'
  exact enough i hi' hi

theorem polynomial (hl : Hard dimension) (P : Polynomial ℕ)
    (d : ∀ i, ViewObserver i) (hd : Small d P) (c : ℕ)
    (h : ∀ᶠ i in atTop, P.eval i ≤ c * (i+1)^12) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (d i))) := by
  apply rate_secure hl P d hd
  filter_upwards [h,eventually_ge_atTop ((486*(c+1))*(486*(c+1)))] with i hi hi'
  have hs : c < Nat.sqrt i / 486 := (Nat.le_div_iff_mul_le (by decide : 0 < 486)).mpr
    ((Nat.mul_comm _ _).le.trans (Nat.le_sqrt.mpr hi'))
  exact hi.trans_lt (Nat.mul_lt_mul_of_pos_right hs (by positivity))

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeInterior
