import FormalProof4FHE.LWE.GSWOneCircularNativeScaleSecurity

/-! # A full fresh GSW bound under cubic binary LWE -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeSize
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix
  (atRoot smaller square_bound poly_mono index_negligible)
open NativeBlock (Price Apart Consistent shortfall)
open NativeInterior (Avoids reading_bound outside outside_fixed)
open NativeMeasure (law real_law zero_law)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open Switch.Slice.Partial.Graph.Gates (independent)
open Switch.Slice.Partial.Graph.Gates.Unread (Entries heavy uses minimum footprint)
open Switch.Slice.Partial.Graph.Gates.Unread (loss negligible_loss count_heavy)
open Tangent.Clique.Direct.Reorder.Block.Fixed

/-! ## A common LWE comparison for the original fresh key and the zero key -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "S" => StoredParity.Circuit.wires k
local notation "pub" => publicSamples k
local notation "g" => native k
local notation "realView" => GSWOneCircular.real (native k) N pub (fresh k)
local notation "zeroView" => GSWOneCircular.zero (native k) N pub (fresh k)
local notation "idealView" => GSWOneCircular.ideal (native k) N pub
local notation "Ks" => Bits (dimension k)
local notation "Move" => Bits (dimension k) → HelperEntropy.Observation k
local notation "Choice" => Bits (dimension k) → Finset (Fin (dimension k))
local notation "Cost" P:arg => Polynomial.eval k (queryPoly P)

/-- A shift fixed by the bits outside a free block. -/
theorem translated (P : Polynomial ℕ) {d : ℕ} {δ : ℝ}
    (hp : Price k (fresh k) d (Cost P) 1 δ) (hδ : 0 ≤ δ)
    (f : ViewObserver k) (hf : Mixture S f (P.eval k)) (T : Choice) (ht : Consistent T)
    (Z : Move) (hz : ∀ s v, Apart (T s) s v → Z v = Z s) :
    |(𝔼 s, law k Z s f) - score idealView f| ≤ δ + 𝔼 s, shortfall k d (T s) := by
  let F := NativeResize.query k f ∘ Z
  have hg (s : Ks) := NativeResize.query_gate k _ P hf (Z s)
  have hm (s : Ks) : NativeBlock.Few k F (T s) s 1 := by
    refine ⟨{NativeBlock.row k (F s)},by simp,fun v hv ↦ ?_⟩
    simp only [Finset.mem_singleton,F,Function.comp_apply,hz s v hv]
  have hu := NativeBlock.priced k (fresh k) hp hδ F hg T ht hm
  rw [← Finset.expect_const (ι := Ks) Finset.univ_nonempty (score idealView f),
    ← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans ?_
  simp only [NativeBlock.loss,F,Function.comp_apply,NativeResize.query_fair] at hu
  exact hu

theorem comparison (P : Polynomial ℕ) {d : ℕ} {δ : ℝ}
    (hp : Price k (fresh k) d (Cost P) 1 δ) (hδ : 0 ≤ δ)
    (f : ViewObserver k) (hf : Mixture S f (P.eval k)) (T : Choice) (ht : Consistent T) :
    advantage g N pub (fresh k) f ≤ NativeInterior.error k T f +
      (δ + 𝔼 s, shortfall k d (T s)) + (δ + 𝔼 s, shortfall k d (T s)) := by
  have hu := translated k P hp hδ f hf T ht (outside k T) (outside_fixed k T ht)
  have hz := translated k P hp hδ f hf T ht 0 (fun _ _ _ ↦ rfl)
  change |score realView f - score zeroView f| ≤ _
  rw [← real_law,← zero_law]
  refine (abs_sub_le _ (score idealView f) _).trans
    (add_le_add ?_ ((abs_sub_comm _ _).le.trans hz))
  refine (abs_sub_le _ (𝔼 s, law k (outside k T) s f) _).trans (add_le_add ?_ hu)
  rw [← Finset.expect_sub_distrib]
  exact Finset.abs_expect_le _ _

end

/-! ## A gate bound for arbitrary binary LWE block dimensions -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "S" => StoredParity.Circuit.wires k
local notation "pub" => publicSamples k
local notation "g" => native k
local notation "Cells" => Finset (Fin (dimension k))
local notation "view" => StoredParity.Circuit.View k
local notation "Cost" P:arg => Polynomial.eval k (queryPoly P)

def Limit (d b : ℕ) :=
  ∃ m : ℕ, 0 < m ∧ b < (m*N - m*(m*d)) * minimum k

theorem block {d b : ℕ} (h : Limit k d b) (V : Entries N) (hv : V.card ≤ b+1) :
    ∃ A : Cells, d ≤ A.card ∧ Avoids k A V := by
  obtain ⟨m,hm,hb⟩ := h
  let _ : NeZero m := ⟨hm.ne'⟩
  have ht : 0 < minimum k := Nat.pos_of_ne_zero (fun h ↦ by simp [h] at hb)
  have he : (heavy V (minimum k)).card ≤ m*N - m*(m*d) :=
    le_of_mul_le_mul_right ((count_heavy V _).trans (hv.trans hb)) ht
  have hi : 0 < m*N - m*(m*d) := Nat.pos_of_ne_zero (fun h ↦ by rw [h,zero_mul] at hb; omega)
  exact independent (m := m) (d := d) (heavy V (minimum k)) (by omega)

def Reads (d : ℕ) (f : view → Bool) :=
  ∃ (A : Cells) (V : Entries N), d ≤ A.card ∧ Avoids k A V ∧ uses g pub f V

theorem read_of_limit {f : view → Bool} {d b : ℕ} (hf : Builds S {f} b) (h : Limit k d b) :
    Reads k d f := by
  obtain ⟨V,hv,hr⟩ := footprint _ _ hf
  obtain ⟨A,hd,ha⟩ := block k h V hv
  exact ⟨A,V,hd,ha,hr⟩

theorem reads_bound (P : Polynomial ℕ) {d : ℕ} {δ : ℝ}
    (hp : Price k (fresh k) d (Cost P) 1 δ) (hδ : 0 ≤ δ)
    (f : view → Bool) (hf : Mixture S (fun x ↦ pure (f x)) (P.eval k)) (hr : Reads k d f) :
    advantage g N pub (fresh k) (fun X ↦ pure (f X)) ≤ loss k + δ + δ := by
  obtain ⟨A,V,hd,ha,hf'⟩ := hr
  have hu := comparison k P hp hδ _ hf (fun _ ↦ A) (fun _ _ _ ↦ rfl)
  have hz : shortfall k d A = 0 := ite_eq_right (not_lt.mpr hd)
  simp only [hz,Finset.expect_const Finset.univ_nonempty,add_zero] at hu
  exact hu.trans (add_le_add (add_le_add (reading_bound k (fun _ ↦ A) V
    (fun _ ↦ ha) f hf') le_rfl) le_rfl)

theorem sparse (d : ℕ → ℕ) (hd : ∀ i, d i ≤ dimension i) (hl : Hard d) (P : Polynomial ℕ)
    (f : ∀ i, StoredParity.Circuit.View i → Bool) (hf : Circuit.Gates f P)
    (hr : ∀ᶠ i in atTop, Reads i (d (atRoot i)) (f i)) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (Circuit.observe f i))) := by
  obtain ⟨ε,he,h⟩ := NativeScale.pricing d hd hl (queryPoly P) 1
  have hf' := small_pure hf
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add
    (negligible_ofReal_add negligible_loss he) he)
  filter_upwards [hr,h] with i hi hi'
  rw [Polynomial.eval_one] at hi'
  exact ENNReal.ofReal_le_ofReal (reads_bound i P hi'.2 hi'.1 _ (hf' i) hi)

theorem gates (d : ℕ → ℕ) (hd : ∀ i, d i ≤ dimension i) (hl : Hard d) (P : Polynomial ℕ)
    (f : ∀ i, ViewObserver i) (hf : Small f P)
    (h : ∀ᶠ i in atTop, Limit i (d (atRoot i)) (P.eval i)) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (f i))) := by
  obtain ⟨u,hu,hadv⟩ := choose_observer f hf
  refine negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal (hadv i)) (sparse d hd hl P u hu ?_)
  filter_upwards [h] with i hi
  exact read_of_limit i (hu i) hi

end

/-! ## Full fresh-key security through gate counts of order k to the power 27/2 -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "D" => cubic (atRoot k)

theorem scale_bound (hk : 9 ≤ k) : D ≤ 27 * (k+1) * Nat.sqrt k := by
  have hs : 3 ≤ Nat.sqrt k := Nat.le_sqrt.mpr hk
  have he : (Nat.sqrt k)^2 ≤ k + 1 := by
    rw [sq]
    exact (Nat.le_sqrt.mp le_rfl).trans (Nat.le_succ k)
  calc
    D ≤ (3 * Nat.sqrt k)^3 := by
      unfold cubic atRoot
      gcongr
      omega
    _ = 27 * (Nat.sqrt k)^2 * Nat.sqrt k := by ring
    _ ≤ _ := by gcongr

def rate (i : ℕ) := (Nat.sqrt i / 27) * (i+1)^13

theorem enough (hk : 9 ≤ k) {b : ℕ} (h : b < rate k) : Limit k D b := by
  let a := Nat.sqrt k / 27
  let m := a * (k+1)^3
  have ha : 0 < a := Nat.pos_of_ne_zero fun e ↦ by
    change b < a * (k+1)^13 at h
    rw [e,zero_mul] at h
    omega
  have h₁ : m * D ≤ (k+1)^5 := by
    have hh : a * 27 ≤ Nat.sqrt k := Nat.div_mul_le_self _ _
    have hs : Nat.sqrt k * Nat.sqrt k ≤ k+1 := (Nat.le_sqrt.mp le_rfl).trans (Nat.le_succ k)
    calc
      _ ≤ m * (27 * (k+1) * Nat.sqrt k) := Nat.mul_le_mul_left _ (scale_bound k hk)
      _ = (a*27) * Nat.sqrt k * (k+1)^4 := by unfold m; ring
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

theorem rate_secure (hl : Hard cubic) (P : Polynomial ℕ)
    (d : ∀ i, ViewObserver i) (hd : Small d P) (h : ∀ᶠ i in atTop, P.eval i < rate i) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (d i))) := by
  apply gates cubic fits hl P d hd
  filter_upwards [h,eventually_ge_atTop 9] with i hi hi'
  exact enough i hi' hi

theorem polynomial (hl : Hard cubic) (P : Polynomial ℕ)
    (d : ∀ i, ViewObserver i) (hd : Small d P) (c : ℕ)
    (h : ∀ᶠ i in atTop, P.eval i ≤ c * (i+1)^13) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (d i))) := by
  apply rate_secure hl P d hd
  filter_upwards [h,eventually_ge_atTop ((27*(c+1))*(27*(c+1)))] with i hi hi'
  have hs : c < Nat.sqrt i / 27 := (Nat.le_div_iff_mul_le (by decide : 0 < 27)).mpr
    ((Nat.mul_comm _ _).le.trans (Nat.le_sqrt.mpr hi'))
  exact hi.trans_lt (Nat.mul_lt_mul_of_pos_right hs (by positivity))

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeSize
