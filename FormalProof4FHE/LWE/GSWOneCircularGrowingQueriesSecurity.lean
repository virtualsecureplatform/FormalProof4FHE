import FormalProof4FHE.LWE.GSWOneCircularLayerBudgetSecurity

/-! # Growing circuit depth and binary degree with quartic adaptive queries -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.GrowingQueries
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open IntervalCover (noise)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open LayerQueries (Reader SignalsAt)
open MaskLayers (digits)
open FreeSet (aux)
open PrecisionBudget (span)
open FreeSet (rounds)
open DigitSlice (Observers)

open LayerBudget (Plan Covered)

/-! ## Allocating growing depth, question count and degree within one limit -/

section

variable {d m a t r c v b j n u : ℕ}
variable (k : ℕ)
local notation "L" => span k
local notation "R" => rounds k
local notation "B" => digits k
local notation "w" => width (FreeSet.index k)

def extra (k : ℕ) := 4 * span k / rounds k ^ 2 + 1

theorem enough (hr : 1 ≤ R) (hs : R^3 ≤ L) :
    R^3 ≤ w ∧ w ≤ R^3 * extra k := by
  refine ⟨hs.trans ((Nat.le_mul_of_pos_right _ hr).trans (FreeSet.below k)),?_⟩
  have he := Nat.lt_div_mul_add (a := 4*L) (show 0 < R^2 by positivity)
  refine (FreeSet.above k hr).trans ?_
  calc
    _ = 4*L*R := by ring
    _ ≤ (4*L / R^2 * R^2 + R^2)*R := Nat.mul_le_mul_right _ he.le
    _ = _ := by unfold extra; ring

theorem overhead (hr : 1 ≤ R) (hs : R^3 ≤ L) :
    ((extra k+4)*B+2)*R ≤ 101*L := by
  have h₂ : R^2 ≤ L := (Nat.pow_le_pow_right hr (by decide : 2 ≤ 3)).trans hs
  have h₁ : R ≤ L := Nat.log_le_self _ _
  calc
    _ ≤ ((extra k+4)*(11*R)+2)*R := by gcongr; exact MaskLayers.short k hr
    _ = 11*(4*L/R^2*R^2) + 55*R^2 + 2*R := by unfold extra; ring
    _ ≤ _ := by have := Nat.div_mul_le_self (4*L) (R^2); omega

end

section

theorem tiny (c : ℕ) :
    ∀ᶠ i in atTop, c * ((extra i+4)*digits i+2) ≤ span i := by
  filter_upwards [FreeSet.ready,FreeSet.sparsity 1,
    FreeSet.growing.eventually (eventually_ge_atTop (101*c))] with i hi hv he
  have hr : 1 ≤ rounds i := hi.2.1
  have hs : rounds i^3 ≤ span i := by unfold FreeSet.amount at hv; omega
  have hh := Nat.mul_le_mul_left c (overhead i hr hs)
  apply Nat.le_of_mul_le_mul_right _ hr
  nlinarith only [hh,Nat.mul_le_mul_left (span i) he]

/-- The scale c expresses any fixed positive margin 1/c. -/
theorem slack (c : ℕ) (hc : 0 < c) :
    ∀ᶠ i in atTop, ∀ d v b j : ℕ, b ≤ 2^j →
      c * (d*rounds i + 2*(v*rounds i^3) + j) + span i ≤ 5*c*span i →
        Plan i d v b := by
  filter_upwards [FreeSet.ready,FreeSet.sparsity 1,tiny (2*c),
    MaskLayers.lower_order (10*c)] with i hi hv ht hl
  intro d v b j hb hs
  have hr : 1 ≤ rounds i := hi.2.1
  have hw : rounds i^3 ≤ span i := by unfold FreeSet.amount at hv; omega
  obtain ⟨h₁,h₂⟩ := enough i hr hw
  refine ⟨extra i,rounds i^3,j,h₁,h₂,hb,?_⟩
  have hd : d * rounds i ≤ 5*span i := by
    apply Nat.le_of_mul_le_mul_left _ hc
    nlinarith only [hs,Nat.le_add_right (d*rounds i) (2*(v*rounds i^3)),
      Nat.mul_le_mul_left c (Nat.le_add_right (d*rounds i + 2*(v*rounds i^3)) j),
      Nat.mul_le_mul_left c (Nat.le_add_right (d*rounds i) (2*(v*rounds i^3)))]
  have ha : 2*c*d * (Nat.log 2 (rounds i)+9) ≤ span i := by
    nlinarith only [Nat.mul_le_mul_left d hl,hd]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*c by omega)
  unfold MaskLayers.digits at ht ⊢
  nlinarith only [ht,ha,hs]

end

/-! ## Quartic adaptive question count and growing degree and depth -/

section

def layers (k : ℕ) := span k / (2 * rounds k)

def degree (k : ℕ) := span k / (8 * rounds k ^ 3)

theorem degree_grows : Tendsto degree atTop atTop := by
  apply tendsto_atTop.mpr
  intro a
  filter_upwards [FreeSet.ready,FreeSet.sparsity a] with k hi ha
  have hr : 0 < rounds k := hi.2.1
  exact (Nat.le_div_iff_mul_le (by positivity : 0 < 8*rounds k^3)).mpr
    ((Nat.mul_le_mul_left a (Nat.mul_le_mul_right _ (by decide : 8 ≤ 128))).trans ha)

theorem layers_grow : Tendsto layers atTop atTop := by
  apply tendsto_atTop.mpr
  intro a
  filter_upwards [FreeSet.ready,FreeSet.sparsity a] with k hi ha
  have hr : 0 < rounds k := hi.2.1
  exact (Nat.le_div_iff_mul_le (by positivity : 0 < 2*rounds k)).mpr
    ((Nat.mul_le_mul_left a (Nat.mul_le_mul (by decide : 2 ≤ 128)
      (Nat.le_self_pow (by decide) _))).trans ha)

theorem quartic :
    ∀ᶠ k in atTop, ∀ d v b : ℕ,
      d ≤ layers k → v ≤ degree k → b ≤ (k+1)^4 → Plan k d v b := by
  filter_upwards [FreeSet.ready,FreeSet.sparsity 1,slack 8 (by decide)] with i hi hs hh
  intro d v b hd hv hb
  have hr : 0 < rounds i := hi.2.1
  have hl : 32 ≤ span i := by
    have hx : 0 < rounds i^3 := by positivity
    unfold FreeSet.amount at hs
    omega
  have h₁ := (Nat.le_div_iff_mul_le (by positivity : 0 < 2 * rounds i)).mp hd
  have h₂ := (Nat.le_div_iff_mul_le (by positivity : 0 < 8 * rounds i ^ 3)).mp hv
  have hk : i+1 ≤ 2^(span i+1) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (i+1)).le
  apply hh d v b ((span i+1)*4) (by rw [pow_mul]; exact hb.trans (Nat.pow_le_pow_left hk _))
  nlinarith only [h₁,h₂,hl]

def Allowed (k M : ℕ) (F : ViewObserver k) :=
  ∃ (W : Set (StoredParity.Circuit.View k → Bool)) (m d c v b : ℕ),
    m ≤ M ∧ c ≤ M ∧ d ≤ layers k ∧ v ≤ degree k ∧ b ≤ (k+1)^4 ∧
    SignalsAt k (width (FreeSet.index k)) W ∧ Reader W m d c v b F

theorem covered :
    ∀ᶠ k in atTop, ∀ (M : ℕ) (F : ViewObserver k), Allowed k M F → Covered k M F := by
  filter_upwards [quartic] with i hi
  rintro M F ⟨W,m,d,c,v,b,hm,hc,hd,hv,hb,hw,hf⟩
  exact ⟨W,m,d,c,v,b,hm,hc,hi d v b hd hv hb,hw,hf⟩

theorem secure (hl : OuterLWE.Secure FreeSet.index aux) (P Q : Polynomial ℕ)
    (F : Observers) (hf : Small F P) (hc : ∀ᶠ i in atTop, Allowed i (Q.eval i) (F i)) :
    DigitSlice.Secure noise F := by
  refine LayerBudget.secure hl P Q F hf ?_
  filter_upwards [hc,covered] with i h hi
  exact hi _ _ h

theorem stored (hl : OuterLWE.Secure FreeSet.index aux) (P Q : Polynomial ℕ)
    (F : Observers) (hf : Small F P)
    (hc : ∀ᶠ i in atTop, ∃ m d c v b, m ≤ Q.eval i ∧ c ≤ Q.eval i ∧
      d ≤ layers i ∧ v ≤ degree i ∧ b ≤ (i+1)^4 ∧ Reader (wires i) m d c v b (F i)) :
    DigitSlice.Secure noise F := by
  refine secure hl P Q F hf ?_
  filter_upwards [hc,FreeSet.ready] with i h hi
  obtain ⟨m,d,c,v,b,hm,hc,hd,hv,hb,hw⟩ := h
  exact ⟨_,m,d,c,v,b,hm,hc,hd,hv,hb,LayerQueries.wires (MaskLayers.range i hi.2.1).1,hw⟩

theorem family (hl : OuterLWE.Secure FreeSet.index aux) :
    Operational.Reusable noise ∧
    ∀ (P Q : Polynomial ℕ) (F : Observers), Small F P →
      (∀ᶠ i in atTop, Allowed i (Q.eval i) (F i)) → DigitSlice.Secure noise F :=
  ⟨Operational.interval_correct,secure hl⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.GrowingQueries
