import FormalProof4FHE.LWE.GSWOneCircularRoundingTailComparison

/-! # Full stored security from a public query with square at most a constant times d log d -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.RoundingTail
open OracleComp Matrix Filter Finset
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open StoredParity.Circuit.Correction.Worst.Padding
open TFHE.NoiseBounds
open FreeSet (aux rounds)
open OnePairPhase (Cost)
open PublicRefresh (row)
open BoundedMoment
open ActiveSet (Full)
open IntervalCover (noise)
open RefreshTrace (Slots)

open CoarseQuery (inflate risk)

/-! ## A single power of two with square at most a constant times d log d -/

section

variable (k : ℕ)
local notation "d" => aux k
local notation "n" => Nat.choose (aux k) 2
local notation "w" => width (FreeSet.index k)
local notation "t" => (width (FreeSet.index k)/3)
local notation "p" => modulus (FreeSet.index k)

variable {v : ℕ} [NeZero v]

variable {l : ℕ}

variable {u : ℕ} [NeZero u]

variable {m : ℕ}

def size := d*(Nat.log 2 d+1)
def half := Nat.log 2 (size k)/2
def sample := 8 * 2^(half k)
def bits := min (half k+9) w

theorem joins : w = w-bits k+bits k :=
  (Nat.sub_add_cancel (min_le_right _ w)).symm

theorem split : p = 2^(w-bits k)*2^(bits k) := by
  rw [← pow_add,← joins]
  unfold modulus
  rfl

theorem square (hd : 0 < d) :
    16*d*(Nat.log 2 d+1) ≤ (sample k)^2 ∧ (sample k)^2 ≤ 64*size k := by
  have hp : 0 < size k := by unfold size; positivity
  have hh : (sample k)^2 = 64 * (2^(2*half k)) := by
    rw [sample,mul_pow,← pow_mul,mul_comm (half k),show (8:ℕ)^2=64 by decide]
  have hu : 2 * half k ≤ Nat.log 2 (size k) := by unfold half; omega
  have hl : Nat.log 2 (size k)+1 ≤ 2*half k+2 := by unfold half; omega
  have hx := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (size k)).trans_le
    (Nat.pow_le_pow_right (by decide) hl)
  rw [pow_add] at hx
  rw [hh, mul_assoc 16]
  refine ⟨?_,Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right (by decide) hu).trans
    (Nat.pow_log_le_self 2 hp.ne'))⟩
  change 16 * size k ≤ _
  omega

theorem enough (hr : 16 ≤ rounds k) : bits k = half k+9 ∧ d ≤ 2^(w-bits k) := by
  obtain ⟨hd,hb⟩ := GateGrowth.dimension_bound k hr
  have hs : 0 < size k := by unfold size; positivity
  have ht : size k < 2^(4*rounds k) := by
    have hl := Nat.log_lt_self 2 hd.ne'
    unfold size
    rw [show 4*rounds k=2*rounds k+2*rounds k by omega,pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt hb (by omega)
  have h₁ : half k < 2*rounds k := by
    have := Nat.log_lt_of_lt_pow hs.ne' ht
    unfold half
    omega
  have hw : 65536*rounds k ≤ w :=
    (Nat.mul_le_mul_right _ (GateGrowth.span_large k hr).1).trans (FreeSet.below k)
  have he : bits k = half k+9 := min_eq_left (by omega)
  exact ⟨he,hb.le.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩

theorem modulus_bound (hr : 16 ≤ rounds k) :
    2^(bits k) = 64*sample k ∧
    2*2^(w-bits k)+d ≤ sample k*2^(w-bits k) ∧
    16*d*(Nat.log 2 d+1) ≤ (sample k)^2 ∧
    (2^(bits k))^2 ≤ 512^2*(d*(Nat.log 2 d+1)) := by
  obtain ⟨he,hd⟩ := enough k hr
  have hp : 2^(bits k) = 64*sample k := by rw [he,pow_add,sample]; ring
  obtain ⟨hm,hb⟩ := square k (GateGrowth.dimension_bound k hr).1
  refine ⟨hp,?_,hm,?_⟩
  · have hh : 3 ≤ sample k := by
      unfold sample
      have hi : 0 < 2^(half k) := by positivity
      omega
    exact le_trans (by omega) (Nat.mul_le_mul_right _ hh)
  rw [hp,mul_pow]
  change 64^2 * _ ≤ 512^2 * size k
  omega

theorem capacity (hr : 16 ≤ rounds k) : 48*n*t ≤ d^3 := by
  have hd : 48*t ≤ d := by
    have hh : 16*w ≤ d := Nat.mul_le_mul_right _ (by omega : 16 ≤ 2*rounds k)
    omega
  have hn : n ≤ d^2 := by
    rw [Nat.choose_two_right,sq]
    exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  rw [mul_right_comm,pow_succ']
  exact Nat.mul_le_mul hd hn

end

/-! ## A public query of order square root of d log d -/

section

variable (k : ℕ)
local notation "d" => aux k
local notation "n" => Nat.choose (aux k) 2
local notation "w" => width (FreeSet.index k)
local notation "t" => (width (FreeSet.index k)/3)
local notation "p" => modulus (FreeSet.index k)
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "R" => ZMod (modulus (FreeSet.index k))
local notation "Map" => IntervalTriangle.Table k → (Fin (aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k))

variable {v : ℕ} [NeZero v]

variable {l : ℕ}

variable {u : ℕ} [NeZero u]

variable {m : ℕ}

variable {j : ℕ}

theorem input (hu : u = 2^j) (hv : v = 2^l) (hw : w = j+l) (hp : p = u*v) (c : Col) :
    Cost k (fun X ↦ inflate hp (short k u v (row k c X))) (adder w + adder w) := by
  have hr := PublicRefresh.read_cost k c
  have hq : p = 2^w := by unfold modulus; rfl
  constructor
  · intro i
    have hh := plus hq (hr.1 i) (constant (↑(u/2:ℕ):R))
    exact (CoarseRefresh.project k hu hv hw hp hh).budget (by omega)
  have hh := plus hq hr.2 (constant (↑(p/4:ℕ):R))
  exact (CoarseRefresh.project k hu hv hw hp hh).budget (by omega)

theorem build (hu : u = 2^j) (hv : v = 2^l) (hw : w = j+l) (hp : p = u*v)
    (c : Col) {V : Map} (P : Polynomial ℕ) (hs : Cost k V (P.eval k)) :
    Cost k (run k hp c V) ((AverageRefresh.work P).eval k) := by
  have h := bundle (PublicRefresh.supply k c (input k hu hv hw hp c))
  have hh := PublicRefresh.compose k h hs
  exact ⟨fun i ↦ (hh.1 i).budget (AverageRefresh.budget k P),
    hh.2.budget (AverageRefresh.budget k P)⟩

def Accurate (m : ℕ) :=
  ∃ (c : Col) (j : ℕ → Col) (V : Map), Slots k c j V ∧ Cost k V m ∧
    (d:ℝ)^3 * risk k (split k) c V ≤ 1

theorem sufficient (hr : 16 ≤ rounds k) (hs : SmudgedRow.Ready k) (P : Polynomial ℕ)
    (h : Accurate k (P.eval k)) : AverageRefresh.Available k 0 ((AverageRefresh.work P).eval k) := by
  obtain ⟨c,j,V,hj,hv,he⟩ := h
  obtain ⟨hd,hb,hm,_⟩ := modulus_bound k hr
  refine ⟨c,j,run k (split k) c V,keeps k (split k) hj,
    build k rfl rfl (joins k) (split k) c P hv,?_⟩
  have ht := transfer k hs hr (split k) hd hb c V
  have hh := penalty_bound k (split k) (GateGrowth.dimension_bound k hr).1 hm
  have hi : 48 * (n:ℝ) * ↑(t:ℕ) ≤ (d:ℝ)^3 := by exact_mod_cast capacity k hr
  refine le_trans (mul_le_mul_of_nonneg_left ht (by positivity)) ?_
  refine le_trans ?_ (le_add_of_nonneg_left (Nat.cast_nonneg _) : (1:ℝ) ≤ _)
  have h₃ : (d:ℝ)^3 * (2 * risk k (split k) c V + penalty k (2^(w-bits k)) (sample k)) ≤ 3 := by
    linarith only [he,hh]
  have hp : 0 < (d:ℝ)^3 := by
    have := (GateGrowth.dimension_bound k hr).1
    positivity
  apply le_of_mul_le_mul_left _ hp
  rw [mul_one,mul_left_comm]
  refine le_trans (mul_le_mul_of_nonneg_left h₃ (by positivity)) ?_
  linarith only [hi]

end

theorem family (hl : OuterLWE.Secure FreeSet.index aux) (P : Polynomial ℕ)
    (h : ∀ᶠ k in atTop, Accurate k (P.eval k)) :
    Operational.Reusable noise ∧ Full := by
  apply AverageRefresh.family hl 0 (AverageRefresh.work P)
  filter_upwards [FreeSet.growing.eventually (eventually_ge_atTop 16),SmudgedRow.ready,h]
    with k hr hs hh using sufficient k hr hs P hh

end FormalProof4FHE.LWE.GSWOneCircular.RoundingTail
