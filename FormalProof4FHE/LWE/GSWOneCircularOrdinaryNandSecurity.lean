import FormalProof4FHE.LWE.GSWOneCircularNandHalveProduct

/-! # From a fresh two-bit NAND to the full stored challenge under binary LWE -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.OrdinaryNand
open OracleComp Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters BoundedMoment
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit (width)
open ActiveSet (Full)
open IntervalCover (noise)
open FreeSet (aux rounds)
open FreshNand (risk)
open OnePairPhase (Cost)
open NandHalve (callsTotal)
open Tangent.Clique.Direct.Flip.Original (size_eq)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

section

variable (k : ℕ)
local notation "d" => aux k
local notation "n" => Nat.choose (aux k) 2
local notation "w" => width (FreeSet.index k)
local notation "t" => (width (FreeSet.index k)/3)
local notation "I" => Fin (aux k)
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "Map" => IntervalTriangle.Table k → (Fin (aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k))

theorem total (hr : 2304 ≤ rounds k) : 36*n*callsTotal k ≤ d^6 := by
  have he : 13824*t ≤ d := by
    calc
      _ = 2*2304*(3*t) := by ring
      _ ≤ 2*rounds k * w :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hr) (Nat.mul_div_le _ _)
  rw [NandHalve.callsTotal]
  calc
    _ ≤ 36*d^2*(t*(12*(32*d^3))) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.choose_le_pow _ _))
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (NandDecrypt.length k (by omega))))
    _ = 13824*t*d^5 := by ring
    _ ≤ d*d^5 := Nat.mul_le_mul_right _ he
    _ = d^6 := by ring

theorem enough (hr : SmudgedRow.Ready k) (h : 2304 ≤ rounds k)
    (a b : Col) (hab : a ≠ b) (P : Polynomial ℕ) {V : Map} (hc : Cost k V (P.eval k))
    (hrisk : (d:ℝ)^6 * risk k a b V ≤ 1)
    (hp : (d:ℝ)^6 * LevelResample.price k ≤ 1) :
    OnePairPhase.Enough k ((BinaryGate.work (NandHalve.price P)).eval k) := by
  have hd : 2 ≤ d := Nat.le_trans (by omega : 2 ≤ 2 * rounds k)
    (Nat.le_mul_of_pos_right _ (by have := hr.large; omega : 0 < w))
  let i : I := ⟨0,by omega⟩
  let j : I := ⟨1,by omega⟩
  obtain ⟨u,hu,he⟩ := NandHalve.result k hr i j a b hab (by omega) P hc
  refine ⟨i,j,u,show (0:ℕ) < 1 from by decide,hu,?_⟩
  have ha : 36*(n:ℝ)*(callsTotal k:ℝ) ≤ (d:ℝ)^6 := by exact_mod_cast total k h
  have ht := mul_le_mul_of_nonneg_right ha
    (FreshNand.allowance_nonneg k a b (by omega) V)
  refine (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)).trans ?_
  unfold FreshNand.allowance at ht ⊢
  linarith only [ht,hrisk,hp]

/-- A single fresh two-bit test at fixed radii, with no self-encrypted input. -/
def Accurate (m : ℕ) :=
  ∃ (a b : Col) (V : Map), a ≠ b ∧ Cost k V m ∧ (d:ℝ)^6 * risk k a b V ≤ 1

end

theorem small : ∀ᶠ i in atTop, (aux i:ℝ)^6 * LevelResample.price i ≤ 1 := by
  have he := scaled (Tangent.Clique.Direct.Flip.Original.size^6) LevelResample.small
  filter_upwards [IntervalDepth.uniform_rate he 0] with i hi
  rw [pow_zero,one_mul,Polynomial.eval_pow,size_eq,Nat.cast_pow] at hi
  have hp : 0 ≤ LevelResample.price i := by unfold LevelResample.price LevelResample.loss; positivity
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _)
    (Nat.cast_le.mpr (IntervalTriangle.room i)) _) hp).trans ?_
  exact (le_max_left _ _).trans (hi.trans (div_le_self (by norm_num) (by simp)))

theorem family (hl : OuterLWE.Secure FreeSet.index aux) (P : Polynomial ℕ)
    (h : ∀ᶠ i in atTop, Accurate i (P.eval i)) : Operational.Reusable noise ∧ Full := by
  apply OnePairPhase.family hl (BinaryGate.work (NandHalve.price P))
  filter_upwards [h,SmudgedRow.ready,FreeSet.growing.eventually (eventually_ge_atTop 2304),small]
    with i hi hr hh hp
  obtain ⟨a,b,V,hab,hv,he⟩ := hi
  exact enough i hr hh a b hab P hv he hp

section

variable (k : ℕ)
local notation "d" => aux k
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "Map" => IntervalTriangle.Table k → (Fin (aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k))

/-- The coins may also select the two input positions. -/
def Randomized (m : ℕ) :=
  ∃ (C : Type) (_ : Fintype C) (μ : ProbComp C) (a b : C → Col) (V : C → Map),
    (∀ c, a c ≠ b c ∧ Cost k (V c) m) ∧
      (d:ℝ)^6 * expectation μ (fun c ↦ risk k (a c) (b c) (V c)) ≤ 1

theorem fix_coins {m : ℕ} (h : Randomized k m) : Accurate k m := by
  obtain ⟨C,inst,μ,a,b,V,hv,he⟩ := h
  obtain ⟨c,hc⟩ := LevelAverage.below μ (fun c ↦ risk k (a c) (b c) (V c))
  exact ⟨a c,b c,V c,(hv c).1,(hv c).2,
    (mul_le_mul_of_nonneg_left hc (by positivity)).trans he⟩

end

theorem randomized (hl : OuterLWE.Secure FreeSet.index aux) (P : Polynomial ℕ)
    (h : ∀ᶠ i in atTop, Randomized i (P.eval i)) : Operational.Reusable noise ∧ Full := by
  apply family hl P
  filter_upwards [h] with i hi using fix_coins i hi

end FormalProof4FHE.LWE.GSWOneCircular.OrdinaryNand
