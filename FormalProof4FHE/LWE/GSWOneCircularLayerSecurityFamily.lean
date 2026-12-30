import FormalProof4FHE.LWE.GSWOneCircularLayerHalveProduct

/-! # Full stored security from a schedule of growing-noise NAND gates -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.LayerSecurity
open OracleComp Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters BoundedMoment
open ActiveSet (Full)
open IntervalCover (noise)
open FreeSet (aux rounds)
open GateResample (risk)
open OnePairPhase (Cost)
open LayerHalve (callsTotal)
open LayerNand (levels Supports)
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit (width)

/-! ## Summing the costs of all gate calls and rerandomizations -/

section

variable (k : ℕ)
local notation "B" => narrowPrecision (FreeSet.index k)
local notation "d" => aux k
local notation "n" => Nat.choose (aux k) 2
local notation "w" => width (FreeSet.index k)
local notation "t" => (width (FreeSet.index k)/3)
local notation "I" => Fin (aux k)
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "Map" => IntervalTriangle.Table k → (Fin (aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k))
local notation "E" => WideCenter.radius k

theorem total (hr : 2880 ≤ rounds k) : 36*n*callsTotal k ≤ d^5 := by
  have he : 17280*t ≤ d := by
    calc
      _ = 2*2880*(3*t) := by ring
      _ ≤ 2*rounds k * w :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hr) (Nat.mul_div_le _ _)
  rw [LayerHalve.callsTotal,LayerNand.calls,ShallowPhase.gates]
  calc
    _ ≤ 36*d^2*(t*(12*(40*d^2))) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.choose_le_pow _ _))
    _ = 17280*t*d^4 := by ring
    _ ≤ d*d^4 := Nat.mul_le_mul_right _ he
    _ = d^5 := by ring

def minimum := d^11

theorem smudge (hr : 1 ≤ rounds k) :
    (d:ℝ)^5 * GateResample.fee k (minimum k) ≤ 1/2 := by
  have hw : w ≤ d := Nat.le_mul_of_pos_left _ (by omega : 0 < 2*rounds k)
  have hb : B ≤ d^2 := by
    have he : B = w^2 := by
      change (FreeSet.index k+1)^4 = ((FreeSet.index k+1)^2)^2
      ring
    rw [he]
    exact Nat.pow_le_pow_left hw _
  have ht : d^5 * (n * (n*B)) ≤ minimum k := by
    refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.choose_le_pow _ _)
      (Nat.mul_le_mul (Nat.choose_le_pow _ _) hb))).trans ?_
    unfold minimum
    exact le_of_eq (by ring)
  have hh : (d:ℝ)^5 * ((n:ℝ) * ((n*B:ℕ):ℝ)) ≤ (minimum k:ℝ) := by exact_mod_cast ht
  unfold GateResample.fee
  rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

theorem resample (hr : 1 ≤ rounds k) (hd : 2 ≤ d)
    (hp : (d:ℝ)^6 * LevelResample.price k ≤ 1) :
    (d:ℝ)^5 * GateResample.price k (minimum k) ≤ 1 := by
  rw [GateResample.price,mul_add]
  have h₁ := smudge k hr
  have h₂ : 2*(d:ℝ)^5 ≤ (d:ℝ)^6 := by
    rw [show 6=5+1 by decide,pow_succ' (d:ℝ) 5]
    gcongr
    exact_mod_cast hd
  have h₃ : (n:ℝ)*(1/2:ℝ)^w ≤ LevelResample.price k := by
    unfold LevelResample.price LevelResample.loss
    exact le_add_of_nonneg_left (by positivity)
  have he := (mul_le_mul h₂ h₃ (by positivity) (by positivity)).trans hp
  linarith only [h₁,he]

/-- Average NAND correctness on fresh ordinary inputs at each required radius. -/
def Accurate (m : ℕ) :=
  ∃ e : ℕ → ℕ, Monotone e ∧ minimum k ≤ e 0 ∧ e (levels k) ≤ E ∧
    ∀ i < levels k, ∃ (a b : Col) (h : ℕ) (V : Map), a ≠ b ∧ minimum k ≤ h ∧
      Cost k V m ∧ (d:ℝ)^5 * risk k a b (2*e i) h (e (i+1)) V ≤ 1

noncomputable def charge := 18 / (d:ℝ)^5

theorem supported (hr : 1 ≤ rounds k) (hd : 2 ≤ d) (P : Polynomial ℕ)
    (hp : (d:ℝ)^6 * LevelResample.price k ≤ 1) (h : Accurate k (P.eval k)) :
    ∃ e, Supports k P e (levels k) (charge k) ∧ e (levels k) ≤ E := by
  obtain ⟨e,he,h₁,h₂,h₃⟩ := h
  refine ⟨e,⟨he,by unfold charge; positivity,?_⟩,h₂⟩
  intro i hi
  obtain ⟨a,b,h,V,hab,hh,hv,hrisk⟩ := h₃ i hi
  refine ⟨a,b,h,minimum k,V,hab,h₁.trans (he (Nat.zero_le i)),hh,hv,?_⟩
  have hd' : 0 < d := by omega
  rw [charge,le_div_iff₀ (by positivity),GateResample.allowance]
  linarith only [resample k hr hd hp,hrisk]

theorem enough (hr : SmudgedRow.Ready k) (h : 2880 ≤ rounds k) (P : Polynomial ℕ)
    (hp : (d:ℝ)^6 * LevelResample.price k ≤ 1) (hc : Accurate k (P.eval k)) :
    OnePairPhase.Enough k ((BinaryGate.work (LayerHalve.price P)).eval k) := by
  have hd : 2 ≤ d := Nat.le_trans (by omega : 2 ≤ 2 * rounds k)
    (Nat.le_mul_of_pos_right _ (by have := hr.large; omega : 0 < w))
  let i : I := ⟨0,by omega⟩
  let j : I := ⟨1,by omega⟩
  have hn : 0 < n := Nat.choose_pos hd
  obtain ⟨e,he,hl⟩ := supported k (by omega) hd P hp hc
  obtain ⟨u,hu,he'⟩ := LayerHalve.result k hr i j ⟨0,hn⟩ (by omega) P e (charge k) he hl
  refine ⟨i,j,u,show (0:ℕ) < 1 from by decide,hu,?_⟩
  have ha : 36*(n:ℝ)*(callsTotal k:ℝ) ≤ (d:ℝ)^5 := by exact_mod_cast total k h
  refine (mul_le_mul_of_nonneg_left he' (Nat.cast_nonneg _)).trans ?_
  have hd' : 0 < d := by omega
  rw [charge,← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [ha]

end

/-! ## Unrestricted stored security conditional on growing-noise gates -/

section

theorem family (hl : OuterLWE.Secure FreeSet.index aux) (P : Polynomial ℕ)
    (h : ∀ᶠ i in atTop, Accurate i (P.eval i)) : Operational.Reusable noise ∧ Full := by
  apply OnePairPhase.family hl (BinaryGate.work (LayerHalve.price P))
  filter_upwards [h,SmudgedRow.ready,FreeSet.growing.eventually (eventually_ge_atTop 2880),
    OrdinaryNand.small] with i hi hr hh hp
  exact enough i hr hh P hp hi

section

variable (k : ℕ)
local notation "d" => aux k
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "Map" => IntervalTriangle.Table k → (Fin (aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k))
local notation "E" => WideCenter.radius k

/-- Private coins may choose the helper radius and positions as well as the circuit. -/
def Randomized (m : ℕ) :=
  ∃ e : ℕ → ℕ, Monotone e ∧ minimum k ≤ e 0 ∧ e (levels k) ≤ E ∧
    ∀ i < levels k, ∃ (C : Type) (_ : Fintype C) (μ : ProbComp C)
        (a b : C → Col) (h : C → ℕ) (V : C → Map),
      (∀ c, a c ≠ b c ∧ minimum k ≤ h c ∧ Cost k (V c) m) ∧
        (d:ℝ)^5 * expectation μ
          (fun c ↦ risk k (a c) (b c) (2*e i) (h c) (e (i+1)) (V c)) ≤ 1

theorem fix_coins {m : ℕ} (h : Randomized k m) : Accurate k m := by
  obtain ⟨e,he,h₁,h₂,h₃⟩ := h
  refine ⟨e,he,h₁,h₂,?_⟩
  intro i hi
  obtain ⟨C,inst,μ,a,b,h,V,hv,hr⟩ := h₃ i hi
  obtain ⟨c,hc⟩ := LevelAverage.below μ
    (fun c ↦ risk k (a c) (b c) (2*e i) (h c) (e (i+1)) (V c))
  exact ⟨a c,b c,h c,V c,(hv c).1,(hv c).2.1,(hv c).2.2,
    (mul_le_mul_of_nonneg_left hc (by positivity)).trans hr⟩

end

theorem randomized (hl : OuterLWE.Secure FreeSet.index aux) (P : Polynomial ℕ)
    (h : ∀ᶠ i in atTop, Randomized i (P.eval i)) : Operational.Reusable noise ∧ Full := by
  apply family hl P
  filter_upwards [h] with i hi using fix_coins i hi

end

end FormalProof4FHE.LWE.GSWOneCircular.LayerSecurity
