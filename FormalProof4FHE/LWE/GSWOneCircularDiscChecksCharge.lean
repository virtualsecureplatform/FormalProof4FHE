import FormalProof4FHE.LWE.GSWOneCircularDiscChecksPositions

/-! # The projected charge and its uniform mean -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.DiscChecks
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open FreeSet (amount)
open ExposedGroups (Records)

open ExposedGroups (clear)
open LabeledProjection (Simulates)

/-! ## Combining a family of bounds with nonnegative coefficients -/

section
variable {I X Y : Type} [DecidableEq I]

structure Discount (β θ : ℝ) : Prop where
  first : 0 ≤ β
  second : 0 ≤ θ
  sum : β + θ ≤ 1

/-- A bound for every subset of the tests implies the corresponding
bound for their product with a separate discount on each test. -/
theorem products (L : (X → Y → ℝ) → ℝ) (g : I → X → Y → ℝ)
    {β θ : ℝ} (hb : 0 ≤ β) (ht : 0 ≤ θ)
    (hL : ∀ f h, L (fun x y ↦ β*f x y + θ*h x y) = β*L f + θ*L h)
    (T : Finset I) {q C : ℝ} {M : X → Y → ℝ}
    (h : ∀ U ⊆ T, L (fun x y ↦ M x y * ∏ i ∈ U, g i x y) ≤ C*q^U.card) :
    L (fun x y ↦ M x y * ∏ i ∈ T, (β + θ*g i x y)) ≤ C*(β+θ*q)^T.card := by
  induction T using Finset.induction_on generalizing M C with
  | empty => simpa using h ∅ (by simp)
  | @insert i T hi ih =>
    have h₁ := ih (C := C) (M := M) (fun U hU ↦ h U (hU.trans (Finset.subset_insert _ _)))
    have h₂ := ih (C := C*q) (M := fun x y ↦ M x y * g i x y) (by
      intro U hU
      have hn : i ∉ U := fun hh ↦ hi (hU hh)
      have he := h (insert i U) (Finset.insert_subset_insert i hU)
      rw [Finset.card_insert_of_notMem hn,pow_succ',← mul_assoc] at he
      simpa only [Finset.prod_insert hn,mul_assoc] using he)
    simp_rw [Finset.prod_insert hi]
    have he (x y) (z : ℝ) :
        M x y * ((β + θ*g i x y)*z) = β*(M x y*z) + θ*(M x y*g i x y*z) := by ring
    simp_rw [he]
    rw [hL,Finset.card_insert_of_notMem hi,pow_succ]
    exact (add_le_add (mul_le_mul_of_nonneg_left h₁ hb)
      (mul_le_mul_of_nonneg_left h₂ ht)).trans_eq (by ring)

theorem combination (L : (X → Y → ℝ) → ℝ) (g : I → X → Y → ℝ)
    {β θ : ℝ} (hb : 0 ≤ β) (ht : 0 ≤ θ)
    (hL : ∀ f h, L (fun x y ↦ β*f x y + θ*h x y) = β*L f + θ*L h)
    (T : Finset I) {q C : ℝ}
    (h : ∀ U ⊆ T, L (fun x y ↦ ∏ i ∈ U, g i x y) ≤ C*q^U.card) :
    L (fun x y ↦ ∏ i ∈ T, (β + θ*g i x y)) ≤ C*(β+θ*q)^T.card := by
  simpa only [one_mul] using products L g hb ht hL T (M := fun _ _ ↦ 1) (q := q)
    (C := C) (by simpa only [one_mul] using h)

end

/-! ## Bounding the projected charge by its uniform mean -/

section
variable (k : ℕ) {n : ℕ}
local notation "m" => amount k
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "bag" => HelperEntropy.Observation k → Finset (Fin (dimension k))
local notation "Dets" => Fin (dimension k) → ViewObserver k
local notation "Idx" => Fin n
local notation "Grid" => Fin n × Fin (2*(k+1)^4) ↪ Fin (dimension k)
local notation "Seq" => Fin n ↪ Fin (dimension k)
local notation "Where" => Finset (Fin n)
local notation "fee" => IntervalFifteen.price k

noncomputable def kept (B : bag) (i : Idx) (j : Seq) (y : Obs) : ℝ :=
  if j i ∉ B y then 1 else 0

noncomputable def charge (β θ : ℝ) (B : bag) (T : Where) (j : Seq) (y : Obs) :=
  ∏ i ∈ T, (β + θ*kept k B i j y)

theorem exact_check (B : bag) (T : Where) :
    (fun (j : Seq) y ↦ ∏ i ∈ T, kept k B i j y) = check k B T := by
  funext j y
  have h : Disjoint (T.map j) (B y) ↔ ∀ i ∈ T, j i ∉ B y := by
    simp [Finset.disjoint_left]
  simp only [check,kept,clear,h,Finset.prod_ite_zero,Finset.prod_const_one]

theorem charge_bound {β θ : ℝ} (h : Discount β θ) (B : bag)
    (T : Where) (j : Seq) (y : Obs) :
    0 ≤ charge k β θ B T j y ∧ charge k β θ B T j y ≤ 1 := by
  have he (i : Idx) : 0 ≤ β + θ*kept k B i j y ∧ β + θ*kept k B i j y ≤ 1 := by
    have h₁ := h.first
    have h₂ := h.second
    unfold kept
    split <;> constructor <;> linarith [h.sum]
  exact ⟨Finset.prod_nonneg fun i _ ↦ (he i).1,Finset.prod_le_one₀
    (fun i _ ↦ (he i).1) fun i _ ↦ (he i).2⟩

theorem drop {β θ : ℝ} (h : Discount β θ) (B : bag) (T : Where) (j : Seq) (y : Obs) :
    charge k β θ B Finset.univ j y ≤ charge k β θ B T j y := by
  have hd := (charge_bound k h B (Finset.univ \ T) j y).2
  have he := (charge_bound k h B T j y).1
  unfold charge at *
  rw [← Finset.prod_sdiff (Finset.subset_univ T)]
  exact mul_le_of_le_one_left he hd

theorem linear (e : Grid) (t : Ks) (z : Obs) (β θ : ℝ) (f h : (Seq) → (Obs) → ℝ) :
    source k e t z (fun j y ↦ β*f j y + θ*h j y) -
      uniform k e (fun j y ↦ β*f j y + θ*h j y) =
    β*(source k e t z f - uniform k e f) + θ*(source k e t z h - uniform k e h) := by
  simp only [source,uniform,expectation,mul_add,Finset.sum_add_distrib,
    Finset.expect_add_distrib,mul_sub,Finset.mul_expect,Finset.mul_sum]
  have hh (b : ℝ) (f : (Seq) → (Obs) → ℝ) :
      source k e t z (fun j y ↦ b*f j y) = b*source k e t z f := by
    simp only [source,expectation,Finset.mul_expect,Finset.mul_sum]
    exact Finset.expect_congr rfl fun u _ ↦
      Finset.sum_congr rfl fun i _ ↦ mul_left_comm _ _ _
  have hβ := hh β f
  have hθ := hh θ h
  simp only [source,expectation,Finset.mul_expect,Finset.mul_sum] at hβ hθ
  linarith only [hβ,hθ]

theorem projected {T : Where} {B : bag} (e : Grid) (t : Ks) (z : Obs)
    (hk : FreeSet.Ready k) {b c : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (hc : ∀ F : offer, Mixture wire F c → Simulates k F ε) {D : Dets}
    (hr : Records k D B) (hd : ∀ i, Mixture wire (D i) b) (ht : T.card + m ≤ n)
    (hc' : n*(b+2) ≤ c) {β θ : ℝ} (hh : Discount β θ) :
    source k e t z (charge k β θ B T) ≤
      uniform k e (charge k β θ B T) + (ε + fee ε) := by
  rw [add_comm,← sub_le_iff_le_add]
  have h := combination (fun f ↦ source k e t z f - uniform k e f) (kept k B)
    hh.first hh.second (linear k e t z β θ) T (C := ε+fee ε) (q := 1) (by
      intro U hU
      rw [exact_check,one_pow,mul_one]
      exact partial_check k e t z hk hc hr hd
        ((Nat.add_le_add_right (Finset.card_le_card hU) _).trans ht) hc')
  refine h.trans (mul_le_of_le_one_right ?_ ?_)
  · unfold IntervalFifteen.price FreshEntropy.loss
    positivity
  rw [mul_one]
  exact pow_le_one₀ (add_nonneg hh.first hh.second) hh.sum

end

end FormalProof4FHE.LWE.GSWOneCircular.DiscChecks
