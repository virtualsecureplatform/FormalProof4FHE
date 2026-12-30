import FormalProof4FHE.LWE.GSWOneCircularLayerSecurityFamily

/-! # Full security from ordinary fresh NAND allowing polynomial noise growth -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.GateGrowth
open OracleComp Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters BoundedMoment
open ActiveSet (Full)
open IntervalCover (noise)
open FreeSet (aux)
open GateResample (risk)
open OnePairPhase (Cost)
open LayerNand (levels)
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit (width)

/-! ## Bounding the number of encrypted layers in the auxiliary dimension -/

section

variable (k : ℕ)
local notation "d" => aux k
local notation "w" => width (FreeSet.index k)
local notation "L" => PrecisionBudget.span k
local notation "r" => FreeSet.rounds k

theorem quadratic (m : ℕ) (hm : 16 ≤ m) : 16*m^2 ≤ 2^m := by
  induction m,hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [pow_succ 2 m]
    nlinarith

theorem span_large (hr : 16 ≤ r) : 65536 ≤ L ∧ 16*r^2 ≤ L := by
  have hl : L ≠ 0 := by
    intro he
    simp [FreeSet.rounds,he] at hr
  have h₁ : 2^r ≤ L := Nat.pow_log_le_self 2 hl
  exact ⟨(Nat.pow_le_pow_right (by decide : 0 < 2) hr).trans h₁,(quadratic r hr).trans h₁⟩

theorem dimension_bound (hr : 16 ≤ r) : 0 < d ∧ d < 2^(2*r) := by
  have hw : 0 < w := by
    change 0 < (FreeSet.index k + 1)^2
    positivity
  have hd : 0 < d := Nat.mul_pos (by omega : 0 < 2*r) hw
  have hl : L < 2^(r+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) L
  refine ⟨hd,?_⟩
  calc
    _ ≤ 2*r*(4*(L*r)) := Nat.mul_le_mul_left _ (FreeSet.above k (by omega))
    _ = 8*r^2*L := by ring
    _ < 8*r^2*2^(r+1) := Nat.mul_lt_mul_of_pos_left hl (by
      have : 0 < r := by omega
      positivity)
    _ = 16*r^2*2^r := by rw [pow_succ]; ring
    _ ≤ 2^r*2^r := Nat.mul_le_mul_right _ (quadratic r hr)
    _ = 2^(2*r) := by rw [← pow_add,two_mul]

theorem layer_bound (hr : 16 ≤ r) : levels k ≤ 219*r := by
  obtain ⟨hd,h⟩ := dimension_bound k hr
  have hl := Nat.log_lt_of_lt_pow hd.ne' h
  unfold LayerNand.levels ShallowPhase.depth ShallowPhase.height
  omega

theorem growth (c : ℕ) (hr : 16 ≤ r) (hc : 256*c ≤ r) : (d^c)^2048 ≤ k+1 := by
  have hm : 2*r*(c*2048) ≤ L := by
    refine le_trans ?_ (span_large k hr).2
    nlinarith only [Nat.mul_le_mul_left (16*r) hc]
  rw [← pow_mul]
  refine (Nat.pow_le_pow_left (dimension_bound k hr).2.le _).trans ?_
  rw [← pow_mul]
  exact (Nat.pow_le_pow_right (by decide) hm).trans (Nat.pow_log_le_self 2 (Nat.succ_ne_zero k))

end

/-! ## Fitting geometric growth below the final decryption tolerance -/

section

variable (k : ℕ)
local notation "d" => aux k
local notation "w" => width (FreeSet.index k)
local notation "E" => WideCenter.radius k
local notation "L" => PrecisionBudget.span k
local notation "r" => FreeSet.rounds k

def budget (g i : ℕ) := LayerSecurity.minimum k * (2*g)^i

theorem mono (g : ℕ) (hg : 1 ≤ g) : Monotone (budget k g) := by
  intro a b hab
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega : 0 < 2*g) hab)

theorem exponent (hr : 16 ≤ r) :
    2*r*(11*2048) + (2048+(L+1))*(219*r) ≤ w/3/3*2048 := by
  have hl := (span_large k hr).1
  have hL : L*r ≤ w := FreeSet.below k
  have hu : w ≤ w/3/3*9+8 := by omega
  have h₁ : 65536*r ≤ L*r := Nat.mul_le_mul_right _ hl
  nlinarith only [hL,hu,h₁,hr]

theorem last (g : ℕ) (hr : 16 ≤ r) (hg : g^2048 ≤ k+1) :
    budget k g (levels k) ≤ E := by
  have hx : (2*g)^2048 ≤ 2^(2048+(L+1)) := by
    rw [mul_pow,pow_add]
    exact Nat.mul_le_mul_left _ (hg.trans
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (k+1)).le)
  have hb' (z : ℕ) : (d^11)^z ≤ 2^(2*r*(11*z)) := by
    rw [← pow_mul,pow_mul 2 (2*r)]
    exact Nat.pow_le_pow_left (dimension_bound k hr).2.le _
  have hb := hb' 2048
  have hm := exponent k hr
  have hn : (2048:ℕ) ≠ 0 := by decide
  generalize (2048:ℕ) = z at hx hb hm hn
  change d^11*(2*g)^levels k ≤ 2^(w/3/3)
  rw [← Nat.pow_le_pow_iff_left hn]
  rw [mul_pow,← pow_mul (2*g),Nat.mul_comm (levels k),pow_mul (2*g)]
  have h₁ := (Nat.pow_le_pow_left hx (levels k)).trans
    (Nat.pow_le_pow_right (by positivity) (layer_bound k hr))
  refine (Nat.mul_le_mul hb h₁).trans ?_
  rw [← pow_mul,← pow_add,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) hm

theorem step (g i : ℕ) : budget k g (i+1) = g*(2*budget k g i) := by
  unfold budget
  rw [pow_succ]
  ring

theorem start (g : ℕ) : budget k g 0 = LayerSecurity.minimum k := by
  simp [budget]

end

/-! ## An equal-radius ordinary NAND test with a polynomial expansion factor -/

section

variable (k : ℕ)
local notation "d" => aux k
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "Map" => IntervalTriangle.Table k → (Fin (aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k))
local notation "r" => FreeSet.rounds k

/-- The error distribution is the same in every column, including the two
independent encrypted bits. The output tolerance is g times the input radius. -/
def Fresh (g m : ℕ) :=
  ∀ i < levels k, ∃ (a b : Col) (V : Map), a ≠ b ∧ Cost k V m ∧
    (d:ℝ)^5 * risk k a b (2*budget k g i) (2*budget k g i) (g*(2*budget k g i)) V ≤ 1

theorem accurate {g m : ℕ} (hr : 16 ≤ r) (hg : 1 ≤ g) (hw : g^2048 ≤ k+1)
    (h : Fresh k g m) : LayerSecurity.Accurate k m := by
  refine ⟨budget k g,mono k g hg,(start k g).ge,last k g hr hw,?_⟩
  intro i hi
  obtain ⟨a,b,V,hab,hv,he⟩ := h i hi
  refine ⟨a,b,2*budget k g i,V,hab,?_,hv,?_⟩
  · have h₁ := mono k g hg (Nat.zero_le i)
    rw [start] at h₁
    omega
  rwa [step]

end

theorem family (hl : OuterLWE.Secure FreeSet.index aux) (P : Polynomial ℕ)
    (g : ℕ → ℕ) (hg : ∀ᶠ k in atTop, 1 ≤ g k ∧ (g k)^2048 ≤ k+1)
    (h : ∀ᶠ k in atTop, Fresh k (g k) (P.eval k)) : Operational.Reusable noise ∧ Full := by
  apply LayerSecurity.family hl P
  filter_upwards [FreeSet.growing.eventually (eventually_ge_atTop 16),hg,h]
    with k hr he hh using accurate k hr he.1 he.2 hh

theorem polynomial (hl : OuterLWE.Secure FreeSet.index aux) (P : Polynomial ℕ)
    (c : ℕ) (h : ∀ᶠ k in atTop, Fresh k ((aux k)^c) (P.eval k)) :
    Operational.Reusable noise ∧ Full := by
  apply family hl P (fun k ↦ (aux k)^c) _ h
  filter_upwards [FreeSet.growing.eventually (eventually_ge_atTop 16),
    FreeSet.growing.eventually (eventually_ge_atTop (256*c))] with k hr hc
  exact ⟨Nat.one_le_pow _ _ (dimension_bound k hr).1,growth k c hr hc⟩

end FormalProof4FHE.LWE.GSWOneCircular.GateGrowth
