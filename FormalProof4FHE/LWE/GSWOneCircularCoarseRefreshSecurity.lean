import FormalProof4FHE.LWE.GSWOneCircularCoarseQueryComparison

/-! # Full stored security from a public query at one small modulus -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.CoarseRefresh
open OracleComp Matrix Filter Finset
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open StoredParity.Circuit.Correction.Worst.Padding
open FreeSet (aux rounds)
open OnePairPhase (Cost)
open PublicRefresh (row)
open UniversalShuffle (integrate)
open DigitRound (chop)
open HelperEntropy (high)
open BoundedMoment (expectation_const)
open ActiveSet (Full)
open IntervalCover (noise)
open RefreshTrace (Slots)
open CoarseQuery (inflate shrink run move risk)

/-! ## One addition and a selection of wires at the live column -/

section

variable (k : ℕ)
local notation "w" => width (FreeSet.index k)
local notation "p" => modulus (FreeSet.index k)
local notation "W" => IntervalTriangle.signals k
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "R" => ZMod (modulus (FreeSet.index k))
local notation "Map" => IntervalTriangle.Table k → (Fin (aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k))
local notation "Stamp" => IntervalTriangle.Table k → ZMod (modulus (FreeSet.index k))

variable {v : ℕ} [NeZero v]

variable {l : ℕ}

variable {u : ℕ} [NeZero u]

variable {j : ℕ}

theorem project (hu : u = 2^j) (hv : v = 2^l) (hw : w = j+l) (hp : p = u*v)
    {f : Stamp} {r : ℕ} (hf : Has W w f r) :
    Has W w (fun X ↦ high hp (chop u v (f X))) r :=
  RoundGate.lift_word k hu hv hw hp (RoundGate.cut k hu hv hw hf)

theorem input (hu : u = 2^j) (hv : v = 2^l) (hw : w = j+l) (hp : p = u*v) (c : Col) :
    Cost k (fun X ↦ inflate hp (shrink u v (move (row k c X)))) (adder w + adder w) := by
  have hr := PublicRefresh.read_cost k c
  have hq : p = 2^w := by unfold modulus; rfl
  constructor
  · intro i
    exact (project k hu hv hw hp (hr.1 i)).budget (Nat.zero_le _)
  have hh := plus hq hr.2 (constant (↑(p/4:ℕ):R))
  exact (project k hu hv hw hp hh).budget (by omega)

theorem build (hu : u = 2^j) (hv : v = 2^l) (hw : w = j+l) (hp : p = u*v)
    (c : Col) {V : Map} (P : Polynomial ℕ) (hs : Cost k V (P.eval k)) :
    Cost k (run k hp c V) ((AverageRefresh.work P).eval k) := by
  have h := bundle (PublicRefresh.supply k c (input k hu hv hw hp c))
  have hh := PublicRefresh.compose k h hs
  exact ⟨fun i ↦ (hh.1 i).budget (AverageRefresh.budget k P),
    hh.2.budget (AverageRefresh.budget k P)⟩

end

/-! ## A single power of two at most 128 times the dimension -/

section

variable (k : ℕ)
local notation "d" => aux k
local notation "n" => Nat.choose (aux k) 2
local notation "w" => width (FreeSet.index k)
local notation "t" => (width (FreeSet.index k)/3)
local notation "p" => modulus (FreeSet.index k)
local notation "trial" s:arg => Tangent.Twin.fixed (narrow (FreeSet.index k)) (Nat.choose (aux k) 2) s
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "Map" => IntervalTriangle.Table k → (Fin (aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k))

variable {v : ℕ} [NeZero v]

variable {l : ℕ}

variable {u : ℕ} [NeZero u]

def bits := min (Nat.log 2 d+7) w
theorem joins : w = w-bits k+bits k :=
  (Nat.sub_add_cancel (min_le_right _ w)).symm

theorem split : p = 2^(w-bits k)*2^(bits k) := by
  rw [← pow_add,← joins]
  unfold modulus
  rfl

theorem bounds (hr : 16 ≤ rounds k) :
    64*(d+1) ≤ 2^(bits k) ∧ 2^(bits k) ≤ 128*d ∧ 2^(bits k) = 2*(2^(bits k)/2) := by
  obtain ⟨hd,hb⟩ := GateGrowth.dimension_bound k hr
  have hm := Nat.log_lt_of_lt_pow hd.ne' hb
  have hw : 65536*rounds k ≤ w :=
    (Nat.mul_le_mul_right _ (GateGrowth.span_large k hr).1).trans (FreeSet.below k)
  have he : bits k = Nat.log 2 d+7 := min_eq_left (by omega)
  have h₂ := Nat.lt_pow_succ_log_self (by decide : 1 < 2) d
  have h₁ := Nat.pow_log_le_self 2 hd.ne'
  rw [he,pow_add]
  rw [pow_succ] at h₂
  norm_num
  omega

theorem capacity (hr : 16 ≤ rounds k) : 32*n*t ≤ d^3 := by
  have hd : 32*t ≤ d :=
    (Nat.mul_le_mul_left _ (Nat.div_le_self w 3)).trans
      (Nat.mul_le_mul_right _ (by omega : 32 ≤ 2*rounds k))
  have hn : n ≤ d^2 := by
    rw [Nat.choose_two_right,sq]
    exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  rw [mul_right_comm,pow_succ']
  exact Nat.mul_le_mul hd hn

def Accurate (m : ℕ) :=
  ∃ (c : Col) (j : ℕ → Col) (V : Map), Slots k c j V ∧ Cost k V m ∧
    (d:ℝ)^3 * risk k (split k) c V ≤ 1

theorem sufficient (hr : 16 ≤ rounds k) (hs : SmudgedRow.Ready k) (P : Polynomial ℕ)
    (h : Accurate k (P.eval k)) : AverageRefresh.Available k 0 ((AverageRefresh.work P).eval k) := by
  obtain ⟨c,j,V,hj,hv,he⟩ := h
  obtain ⟨hd,_,hb⟩ := bounds k hr
  refine ⟨c,j,run k (split k) c V,CoarseQuery.keeps k (split k) hj,
    build k rfl rfl (joins k) (split k) c P hv,?_⟩
  have ht := CoarseQuery.transfer k hs (split k) hd hb c V
  have hm : 0 ≤ risk k (split k) c V := by
    unfold CoarseQuery.risk
    refine expect_nonneg fun s _ ↦ ?_
    rw [← expectation_const (trial s) 0]
    refine integrate _ fun X ↦ expect_nonneg fun Z _ ↦ ?_
    unfold CoarseQuery.loss
    split
    · exact (BitContraction.span_miss _ _ _ _ _).1
    exact le_rfl
  have hi : 32 * (n:ℝ) * ↑(t:ℕ) ≤ (d:ℝ)^3 := by exact_mod_cast capacity k hr
  refine le_trans (mul_le_mul_of_nonneg_left ht (by positivity)) ?_
  refine le_trans ?_ (le_add_of_nonneg_left (Nat.cast_nonneg _) : (1:ℝ) ≤ _)
  refine le_trans ?_ he
  rw [show 16 * (n:ℝ) * ↑(t:ℕ) * (2 * risk k (split k) c V) =
    32 * (n:ℝ) * ↑(t:ℕ) * risk k (split k) c V by ring]
  exact mul_le_mul_of_nonneg_right hi hm

end

theorem family (hl : OuterLWE.Secure FreeSet.index aux) (P : Polynomial ℕ)
    (h : ∀ᶠ k in atTop, Accurate k (P.eval k)) :
    Operational.Reusable noise ∧ Full := by
  apply AverageRefresh.family hl 0 (AverageRefresh.work P)
  filter_upwards [FreeSet.growing.eventually (eventually_ge_atTop 16),SmudgedRow.ready,h]
    with k hr hs hh using sufficient k hr hs P hh

end FormalProof4FHE.LWE.GSWOneCircular.CoarseRefresh
