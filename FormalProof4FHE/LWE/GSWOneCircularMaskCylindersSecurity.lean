import FormalProof4FHE.LWE.GSWOneCircularMaskCylindersMean

/-! # A mean criterion and applications to sums using proper subsets of rows -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.MaskCylinders
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit hiding combine
open StoredParity.Circuit.Correction hiding fixed
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open ActiveSet (Full)
open IntervalCover (noise)
open DigitSlice (Observers)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FreeSet (aux)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open FreeSet (amount)
open IntervalDepth (observe)

/-! ## The mean criterion is also necessary for unrestricted security -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "W" => width k
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "µ" => noise k
local notation "sig" => StoredParity.signal (native k) (n := dimension k) (publicSamples k)
local notation "via" => liftObserver (native k) (dimension k) (publicSamples k)
local notation "Y" => Affine.Body k
local notation "Rows" => Finset (Fin (dimension k))

theorem shifted {D : offer} {a : ℕ} {δ : ℝ}
    (hn : TableParity.Near µ sig (TableMoment.gateBound N M W a) δ)
    (hd : Mixture wire D a) (v : Y) :
    (𝔼 s, |observe k µ D s (sig s) - observe k µ D s (sig s + v)|) ≤
      Real.sqrt (TableMoment.bound k N δ) := by
  have ht := TableMoment.shifted µ sig hn (via D) (IntervalMoment.lift_cost k hd) v
  simp only [TableMoment.shift,IntervalMoment.original,IntervalDepth.real_signal,
    IntervalMoment.additive] at ht
  exact Real.le_sqrt_of_sq_le ht

theorem needed {D : offer} {a : ℕ} {δ : ℝ}
    (hn : TableParity.Near µ sig (TableMoment.gateBound N M W a) δ)
    (hd : Mixture wire D a) (A : Rows) (u : Y) :
    Change k D A u (2*Real.sqrt (TableMoment.bound k N δ)) := by
  intro v
  rw [two_mul]
  refine le_trans ?_ (add_le_add (shifted k hn hd (v+u)) (shifted k hn hd v))
  rw [← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun s _ ↦ ?_
  unfold difference
  split
  · rw [add_assoc,abs_sub_comm (observe k µ D s (sig s))]
    exact abs_sub_le _ _ _
  · exact add_nonneg (abs_nonneg _) (abs_nonneg _)

end

def Mean :=
  ∀ (P : Polynomial ℕ) (F : Observers), Small F P →
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, 0 ≤ ε i ∧ Allowed i (F i) (ε i)

theorem necessary (hl : OuterLWE.Secure FreeSet.index aux) (h : Full) : Mean := by
  intro P F hf
  obtain ⟨δ,he,hn⟩ := IntervalMoment.budget hl h P
  let f (i : ℕ) := TableMoment.bound i (dimension i) (δ i)
  have hp (i : ℕ) : 0 ≤ f i := by
    have h0 := (hn i).1
    unfold f TableMoment.bound
    positivity
  have hr : negligible (fun i ↦ ENNReal.ofReal (Real.sqrt (f i))) := by
    refine TableMoment.root (fun _ ↦ Real.sqrt_nonneg _) ?_
      (TableMoment.small_bound (J := id) (fun _ ↦ le_rfl) IntervalMoment.decay he
        (fun i ↦ (hn i).1))
    exact Eventually.of_forall fun i ↦ (Real.sq_sqrt (hp i)).le
  refine ⟨fun i ↦ 2*Real.sqrt (f i),?_,Eventually.of_forall fun i ↦ ?_⟩
  · simpa only [← two_mul] using negligible_ofReal_add hr hr
  exact ⟨by positivity,∅,by simp,fun _ _ _ ↦ needed i (hn i).2 (hf i) _ _⟩

theorem full_iff (hl : OuterLWE.Secure FreeSet.index aux) : Full ↔ Mean := by
  refine ⟨necessary hl,fun h P F hf ↦ ?_⟩
  obtain ⟨ε,he,hε⟩ := h P F hf
  exact secure hl P F hf he hε

/-! ## All polynomial sizes for signed sums with one omitted direction -/

section

variable (k : ℕ)
local notation "offer" => ViewObserver k
local notation "K" => (k+1)
local notation "m" => amount k
local notation "pairs" => Fin (dimension k) × Fin (dimension k)
local notation "Links" => Finset (Fin (dimension k) × Fin (dimension k))

def Approx (D : offer) (ε : ℝ) :=
  ∃ B : Links, B.card*m^2 ≤ K^10 ∧
    ∀ p : pairs, p.1 ≠ p.2 → p ∉ B → Covers k D p.1 p.2 ε

theorem allowed (hk : 1 ≤ k) {D : offer} {ε : ℝ} (he : 0 ≤ ε) (h : Approx k D ε) :
    Allowed k D (2*ε) := by
  obtain ⟨B,hb,hp⟩ := h
  refine ⟨B,hb,fun p hne hout v ↦ Finset.expect_le Finset.univ_nonempty fun s _ ↦ ?_⟩
  unfold difference
  split
  · rename_i ht
    exact anchored k hk (hp p hne hout) (ht p.1 (by simp)) (ht p.2 (by simp)) _
  · exact mul_nonneg (by norm_num) he

end

theorem approximate (hl : OuterLWE.Secure FreeSet.index aux)
    (P : Polynomial ℕ) (F : Observers) (hf : Small F P) {ε : ℕ → ℝ}
    (he : negligible (fun i ↦ ENNReal.ofReal (ε i)))
    (h : ∀ᶠ i in atTop, 0 ≤ ε i ∧ Approx i (F i) (ε i)) : DigitSlice.Secure noise F := by
  refine secure hl P F hf (ε := fun i ↦ 2*ε i) ?_ ?_
  · simpa only [← two_mul] using negligible_ofReal_add he he
  filter_upwards [h,eventually_ge_atTop 1] with i hi hk
  exact ⟨mul_nonneg (by norm_num) hi.1,allowed i hk hi.1 hi.2⟩

theorem exact_sum (hl : OuterLWE.Secure FreeSet.index aux)
    (P : Polynomial ℕ) (F : Observers) (hf : Small F P)
    (h : ∀ᶠ i in atTop, Approx i (F i) 0) : DigitSlice.Secure noise F := by
  refine approximate hl P F hf (ε := fun _ ↦ 0) ?_ (h.mono fun i hi ↦ ⟨le_rfl,hi⟩)
  simp only [ENNReal.ofReal_zero]
  exact negligible_zero

theorem family (hl : OuterLWE.Secure FreeSet.index aux) :
    Operational.Reusable noise ∧
      ∀ (P : Polynomial ℕ) (F : Observers), Small F P →
        (∀ᶠ i in atTop, Approx i (F i) 0) → DigitSlice.Secure noise F :=
  ⟨Operational.interval_correct,exact_sum hl⟩

end FormalProof4FHE.LWE.GSWOneCircular.MaskCylinders
