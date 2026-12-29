import FormalProof4FHE.LWE.GSWOneCircularTaggedExactInduction

/-! # Security of auxiliary LWE with a growing set of exact responses -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ExactFamily
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open ActiveSet (Full)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FreeSet (aux index rounds)

open IntervalCover.Circuit.Gates.Decode (budget)
open TableParity (Tags)

open TaggedExact (BinaryTags Moments Good)
open PrecisionBudget (span)
open SeedBudget (digits)
open Tangent.Clique.Direct.Flip.Original (size size_eq)

/-! ## A growing number of exact positions at polynomial loss -/

section

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
local notation "Tset" i:arg => Finset (Fin (Nat.choose (aux i) 2))
local notation "price" i:arg => FirstMask.price (aux i) (Nat.choose (aux i) 2) (width (index i))
local notation "w" i:arg => width (index i)
local notation "B" i:arg => narrowPrecision (index i)
local notation "r" i:arg => CleanSample.bits i
local notation "base" i:arg => 10*2^(CleanSample.bits i+1)

def limit (b i : ℕ) := b * span i / digits i

theorem growing : Tendsto (limit 5) atTop atTop := by
  refine tendsto_atTop.2 fun m ↦ ?_
  filter_upwards [SeedBudget.global_grows.eventually (eventually_ge_atTop m)] with i hi
  exact hi.trans (Nat.sub_le _ 2)

theorem rate (i : ℕ) (hr : 1 ≤ rounds i) : base i ≤ 2^(2*digits i) := by
  have hp : 0 < 2 * B i := by unfold narrowPrecision scale; positivity
  have h : 2^(r i+1) ≤ 8 * B i := by
    have := Nat.pow_log_le_self 2 hp.ne'
    rw [CleanSample.bits,pow_succ,pow_succ]
    omega
  have hb : B i ≤ 16 * span i ^ 2 * rounds i ^ 2 := by
    have hm := Nat.pow_le_pow_left (FreeSet.above i hr) 2
    rw [← show (w i)^2 = B i by unfold narrowPrecision width; rw [← pow_mul]]
    exact hm.trans (le_of_eq (by ring))
  have hd := SeedBudget.digits_bound i
  apply le_trans (b := 2^(digits i+3))
  · rw [pow_add 2 (digits i) 3]
    nlinarith only [h,hb,hd]
  exact Nat.pow_le_pow_right (by decide) (by unfold digits; omega)

theorem cost_le (b i t : ℕ) (hr : 1 ≤ rounds i) (ht : t ≤ limit b i) :
    (base i)^t ≤ (i+1)^(2*b) := by
  have hh := (Nat.le_div_iff_mul_le (by unfold digits; omega : 0 < digits i)).mp ht
  refine (Nat.pow_le_pow_left (rate i hr) t).trans ?_
  rw [← pow_mul]
  refine le_trans ?_ (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (Nat.succ_ne_zero i)) (2*b))
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  change 2 * digits i * t ≤ span i * (2*b)
  nlinarith only [hh]

noncomputable def work (P : Polynomial ℕ) := size^2 * (4 * FirstMask.budget 0) + P

theorem prepared (P : Polynomial ℕ) (i : ℕ) (T : Tset i) :
    T.card * (4*price i) + P.eval i ≤ (work P).eval i := by
  have ht : T.card ≤ (aux i)^2 :=
    (show T.card ≤ (aux i).choose 2 by simpa using T.card_le_univ).trans
      (Nat.choose_le_pow _ _)
  have hd := IntervalTriangle.room i
  have hp := FirstMask.bound i 0
  unfold FirstMask.gates at hp
  simp only [work,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_ofNat,
    size_eq]
  exact Nat.add_le_add_right (Nat.mul_le_mul (ht.trans (Nat.pow_le_pow_left hd _))
    (Nat.mul_le_mul_left _ (by omega))) _

end

/-! ## A common pair of starting estimates at the required circuit budget -/

section

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
local notation "χ" i:arg => narrow (index i)
local notation "w" i:arg => width (index i)
local notation "r" i:arg => CleanSample.bits i
local notation "cost" i:arg => (2*(width (index i):ℝ))
local notation "base" i:arg => 10*2^(CleanSample.bits i+1)

theorem initial {Z : Tags} (hp : TableParity.Private Z) (P : Polynomial ℕ) :
    ∃ δ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧ ∀ i, 0 ≤ δ i ∧
      Good (χ i) (Z i) ∅ (P.eval i) (δ i) ∧
      ∃ ε : ℝ, Real.sqrt ε ≤ δ i ∧ Moments (χ i) (Z i) (P.eval i) ε := by
  obtain ⟨ε,he,hn⟩ := TableMoment.robust hp (FirstMask.budget P + P)
  have hc := TableMoment.scale (fun i ↦ (IntervalTriangle.widths i).2.2)
    (fun i ↦ (hn i).1) he
  let δ := fun i ↦ Real.sqrt ((cost i)^2 * ε i)
  have hδ (i : ℕ) : 0 ≤ δ i := Real.sqrt_nonneg _
  refine ⟨δ,TableMoment.root hδ (Eventually.of_forall fun i ↦
    (Real.sq_sqrt (mul_nonneg (sq_nonneg _) (hn i).1)).le) hc,?_⟩
  intro i
  have h := (hn i).2
  rw [Polynomial.eval_add] at h
  refine ⟨hδ i,?_,ε i,?_,fun G hg ↦ h G fun x ↦ budget (hg x) (Nat.le_add_left _ _)⟩
  · intro F hf
    rw [TaggedExact.base]
    apply Real.le_sqrt_of_sq_le
    refine (TableMoment.mean_sq _ _ _).trans (mul_le_mul_of_nonneg_left (h _ ?_) (sq_nonneg _))
    exact fun x ↦ budget (TableParity.pinned hf x)
      ((FirstMask.bound i P).trans (Nat.le_add_right _ _))
  apply Real.sqrt_le_sqrt
  have hw : (1:ℝ) ≤ (w i:ℝ) := by
    exact_mod_cast (show 1 ≤ w i by unfold width scale; exact Nat.one_le_pow 2 _ (by omega))
  exact le_mul_of_one_le_left (hn i).1 (one_le_pow₀ (by linarith))

theorem allowed : ∀ᶠ i in atTop, BinaryTags (IntervalOrdinary.correction i) (r i) := by
  filter_upwards [CleanSample.divides] with i hi
  intro c
  refine ⟨-ResponsePad.height i,dvd_neg.mpr hi,fun s ↦ ?_⟩
  obtain ⟨x,y,hxy,rfl⟩ := Triangle.covers c
  cases hx : s x <;> cases hy : s y <;>
    simp [IntervalOrdinary.entry,ResponsePad.height,binaryEmbed,hx,hy]

theorem zero (i : ℕ) : BinaryTags ((0 : Tags) i) (r i) := fun _ ↦
  ⟨0,dvd_zero _,fun _ ↦ Or.inl rfl⟩

end

/-! ## Conditional security with a growing set of exact tagged responses -/

section

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
local notation "χ" i:arg => narrow (index i)
local notation "regular" => OuterLWE.Secure index aux
local notation "Tset" i:arg => Finset (Fin (Nat.choose (aux i) 2))
local notation "r" i:arg => CleanSample.bits i
local notation "base" i:arg => 10*2^(CleanSample.bits i+1)

def Private (Z : Tags) (b : ℕ) := ∀ P : Polynomial ℕ,
  ∃ γ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (γ i)) ∧
    ∀ᶠ i in atTop, 0 ≤ γ i ∧ ∀ T : Tset i, T.card ≤ limit b i →
      Good (χ i) (Z i) T (P.eval i) (γ i)

theorem secure {Z : Tags} (hp : TableParity.Private Z)
    (hz : ∀ᶠ i in atTop, BinaryTags (Z i) (r i)) (b : ℕ) : Private Z b := by
  intro P
  obtain ⟨δ,hd,hn⟩ := initial hp (work P)
  refine ⟨_,scaled ((Polynomial.X+1)^(2*b)) hd,?_⟩
  filter_upwards [hz,CleanSample.enough,FreeSet.ready] with i hi hr h
  obtain ⟨hh,h₀,ε,hs,hm⟩ := hn i
  refine ⟨by positivity,fun T ht F hf ↦ ?_⟩
  have hy := TaggedExact.many _ _ T hh hs h₀ hm hr.1 (CleanSample.covers i)
    (narrow_support_bound _) hi (prepared P i T) F hf
  refine hy.trans (mul_le_mul_of_nonneg_right ?_ hh)
  rw [Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one]
  exact_mod_cast cost_le b i _ h.2.1 ht

theorem forget {Z : Tags} {b : ℕ} (hs : Private Z b) : TableParity.Private Z := by
  intro P F hf
  obtain ⟨δ,hd,ht⟩ := hs P
  refine negligible_of_eventuallyLE ?_ hd
  filter_upwards [ht] with i hi
  apply ENNReal.ofReal_le_ofReal
  have h := hi.2 ∅ (by simp) _ (hf i)
  rw [TaggedExact.base] at h
  exact (TableMoment.marginal _ _ _).trans h

theorem ordinary (hl : regular) (b : ℕ) : Private 0 b :=
  secure (TableParity.ordinary hl) (Eventually.of_forall zero) b

theorem triangle_iff (b : ℕ) :
    IntervalTriangle.Private ↔ Private IntervalOrdinary.correction b :=
  ⟨fun hp ↦ secure hp allowed b,forget⟩

theorem full (hl : regular) {b : ℕ} (hs : Private IntervalOrdinary.correction b) : Full :=
  IntervalTriangle.sufficient hl (forget hs)

end

end FormalProof4FHE.LWE.GSWOneCircular.ExactFamily
