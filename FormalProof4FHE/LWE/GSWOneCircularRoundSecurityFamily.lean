import FormalProof4FHE.LWE.GSWOneCircularRoundGateTransfer

/-! # Full stored security from an ordinary NAND with short rounding errors -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.RoundSecurity
open OracleComp Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters BoundedMoment
open ActiveSet (Full)
open IntervalCover (noise)
open FreeSet (aux rounds)
open GateResample (risk)
open OnePairPhase (Cost)
open LayerNand (levels)
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit (width)
open GateGrowth (budget)

section

variable (k : ℕ)
local notation "d" => aux k
local notation "n" => Nat.choose (aux k) 2
local notation "w" => width (FreeSet.index k)
local notation "p" => modulus (FreeSet.index k)
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "Map" => IntervalTriangle.Table k → (Fin (aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k))
local notation "E" => WideCenter.radius k
local notation "l₀" => width (FreeSet.index k)/3/3
local notation "Down" l:arg => BatchTranscript (ZMod (2^l)) (aux k) (Nat.choose (aux k) 2) →
  (Fin (aux k) → ZMod (2^l)) × ZMod (2^l)

def factor (c : ℕ) := d^(c+9)

theorem choose {c m : ℕ} (hd : 2 ≤ d) (hm : 0 < m) (hl : factor k c * m ≤ E) :
    ∃ j ≤ l₀, d^8*m ≤ 2^j ∧ 2^j*d^c ≤ factor k c * m := by
  let j := Nat.log 2 (d^8*m) + 1
  have ht : 2^j ≤ 2*(d^8*m) := by
    unfold j
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by positivity))
  have hh : 2^j*d^c ≤ factor k c * m := by
    calc
      _ ≤ d*(d^8*m)*d^c := Nat.mul_le_mul_right _ (ht.trans (Nat.mul_le_mul_right _ hd))
      _ = factor k c*m := by unfold factor; rw [pow_add]; ring
  have hx : 2^j ≤ 2^l₀ :=
    (Nat.le_mul_of_pos_right _ (by positivity : 0 < d^c)).trans (hh.trans hl)
  refine ⟨j,(Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hx,?_,hh⟩
  exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (d^8*m)).le

theorem bound {m u : ℕ} (h : d^8*m ≤ u) :
    (d:ℝ)^6 * RoundLaw.price n u m ≤ 1 := by
  have hx : d^6*n*m ≤ u := by
    refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.choose_le_pow d 2))).trans ?_
    rw [← pow_add]
    exact h
  have hy : (d:ℝ)^6 * (n:ℝ) * (m:ℝ) ≤ u := by exact_mod_cast hx
  unfold RoundLaw.price
  rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [hy]

/-- One ordinary NAND experiment at each allowed smaller modulus. -/
def Accurate (c M₀ : ℕ) :=
  ∀ j ≤ l₀, ∃ (a b : Col) (V : Down (w-j)), a ≠ b ∧
    RoundGate.Size k (w-j) V M₀ ∧
    (d:ℝ)^6 * RoundGate.failure k a b (2^j) (d^c) V ≤ 1

theorem transfer (c m : ℕ) (hd : 2 ≤ d) (hm : 0 < m) (hl : factor k c * m ≤ E)
    (P : Polynomial ℕ) (hg : Accurate k c (P.eval k)) :
    ∃ (a b : Col) (V : Map), a ≠ b ∧ Cost k V ((RoundGate.fee P).eval k) ∧
      (d:ℝ)^5 * risk k a b m m (factor k c * m) V ≤ 1 := by
  obtain ⟨j,hj,h₁,h₂⟩ := choose k hd hm hl
  have hw : 1 ≤ w := by
    change 1 ≤ (FreeSet.index k+1)^2
    exact Nat.one_le_pow _ _ (by omega)
  have he : w = j + (w-j) := by omega
  have hp : p = 2^j*2^(w-j) := by
    rw [← pow_add,← he]
    unfold modulus
    rfl
  have hv : (2:ℕ)^(w-j) = 2*(2^(w-j)/2) := by
    obtain ⟨l,hl'⟩ := Nat.exists_eq_succ_of_ne_zero (show w-j ≠ 0 by omega)
    rw [hl',pow_succ',Nat.mul_div_cancel_left _ (by decide)]
  obtain ⟨a,b,V,hab,hs,hf⟩ := hg j hj
  obtain ⟨T,hT⟩ := RoundGate.transfer k hp hv a b m (d^c) V
  refine ⟨a,b,_,hab,RoundGate.build k rfl rfl he hp V T P hs,?_⟩
  have hu := (RoundGate.increase k a b m h₂ _).trans hT
  refine (mul_le_mul_of_nonneg_left hu (by positivity)).trans ?_
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < d)
  have hx := bound k h₁
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  linarith only [hf,hx,hd']

theorem fresh (c : ℕ) (P : Polynomial ℕ) (hd : 2 ≤ d) (hr : 16 ≤ rounds k)
    (hc : 256*(c+9) ≤ rounds k) (h : Accurate k c (P.eval k)) :
    GateGrowth.Fresh k (factor k c) ((RoundGate.fee P).eval k) := by
  have hg : 1 ≤ factor k c := Nat.one_le_pow _ _ (by omega)
  have hm := GateGrowth.mono k (factor k c) hg
  have he := GateGrowth.last k (d^(c+9)) hr (GateGrowth.growth k (c+9) hr hc)
  change budget k (factor k c) (levels k) ≤ E at he
  intro i hi
  have h₁ : 0 < 2*budget k (factor k c) i := by
    unfold GateGrowth.budget LayerSecurity.minimum factor
    positivity
  have h₂ := (hm (show i+1 ≤ levels k from hi)).trans he
  rw [GateGrowth.step] at h₂
  exact transfer k c _ hd h₁ h₂ P h

end

theorem family (hl : OuterLWE.Secure FreeSet.index aux) (P : Polynomial ℕ)
    (c : ℕ) (h : ∀ᶠ k in atTop, Accurate k c (P.eval k)) :
    Operational.Reusable noise ∧ Full := by
  apply GateGrowth.polynomial hl (RoundGate.fee P) (c+9)
  filter_upwards [FreeSet.growing.eventually (eventually_ge_atTop 16),
    FreeSet.growing.eventually (eventually_ge_atTop (256*(c+9))),h] with k hr hc hg
  have hw : 0 < width (FreeSet.index k) := by
    change 0 < (FreeSet.index k + 1)^2
    positivity
  have hd : 2 ≤ aux k := Nat.le_trans (by omega : 2 ≤ 2*rounds k)
    (Nat.le_mul_of_pos_right _ hw)
  exact fresh k c P hd hr hc hg

end FormalProof4FHE.LWE.GSWOneCircular.RoundSecurity
