import FormalProof4FHE.LWE.GSWOneCircularInsideBudgetParameters

/-! # Adaptive records restricted to a short list of internal products -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.InsideBudget
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open SpareColumns (Limited)
open Mini.Remix (atRoot)
open ColumnEnergy (allowance)
open TFHE.NoiseBounds
open InsideRows (Fits)
open FreshEntropy (reserve)
open PrecisionGates (twoWidths twoWidths_fits)
open IntervalBits (band)

/-! ## A set of order k times the square of the logarithm -/

section

variable (k : ℕ)

variable {h : ℕ}

variable {d : ℕ} {J : Type}

local notation "cost" d:arg => 8 * ((2:ℝ)^scale k)^d

variable {L : Type} [Fintype L]

local notation "R" => Nat.clog 2 (dimension k + 1)
local notation "aux" => twoWidths (atRoot k)

local notation "u" => (Nat.log 2 k + 1)

theorem ceiling (hk : 1 ≤ k) : R ≤ 12*u := by
  have hx : FreshSphere.order k ≤ u := by
    have ht := Nat.log_mono_right (b := 2) (show k+1 ≤ k*2 by omega)
    rw [Nat.log_mul_base Nat.one_lt_two (by omega)] at ht
    exact ht
  exact (FreshSphere.cost k).trans (by omega)

theorem row_cap (hk : 4096 ≤ k) : rows k ≤ 110 * (k+1) * u := by
  have hl : aux ≤ 9*(k+1) := by have := FreshSphere.aux k hk; omega
  have hh := Nat.mul_le_mul (ceiling k (by omega)) hl
  unfold rows reserve
  exact (Nat.add_le_add_right hh _).trans (by nlinarith)

theorem limit (hk : 4096 ≤ k) : threshold k ≤ 1440 * (k+1) * IntervalBits.band k := by
  have hl : R + 1 ≤ 13*u := by have := ceiling k (by omega); omega
  have hh := Nat.mul_le_mul hl (row_cap k hk)
  have ht : k + scale k ≤ 2*(k+1) := by unfold scale; omega
  unfold threshold length
  dsimp only
  refine (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add hh (Nat.mul_le_mul_right (band k) ht)) _) _).trans ?_
  rw [IntervalBits.band]
  have hu : 2*k + 5 ≤ 8*(k+1)*u^2 :=
    (show 2*k+5 ≤ 8*(k+1) by omega).trans
      (Nat.le_mul_of_pos_right _ (by positivity))
  linarith only [hu]

theorem width_bound : ∀ᶠ i in atTop, threshold i ≤ width i := by
  filter_upwards [IntervalBits.band_small 2,
    IntervalBits.log_grows.eventually (eventually_ge_atTop 1440),
    eventually_ge_atTop 4096] with i hi hl hk
  have hb : 1440 ≤ IntervalBits.band i :=
    hl.trans ((Nat.le_succ _).trans (Nat.le_self_pow (by decide : 2 ≠ 0) _))
  have hm : 1440 * IntervalBits.band i ≤ i+1 := by
    rw [sq] at hi
    exact (Nat.mul_le_mul_right _ hb).trans (hi.trans (Nat.le_succ _))
  refine (limit i hk).trans ?_
  rw [mul_right_comm,width,scale,sq]
  exact Nat.mul_le_mul_right _ hm

def initial (i : ℕ) : Finset (Fin (dimension i)) :=
  Finset.univ.map (Fin.castLEEmb (Nat.min_le_right (threshold i) (dimension i)))

theorem initial_size : ∀ᶠ i in atTop, (initial i).card = threshold i := by
  filter_upwards [width_bound] with i hi
  have hp : width i ≤ dimension i := by
    rw [Switch.Slice.Partial.Graph.Owners.Combined.Active.size_eq]
    exact (Nat.pow_le_pow_right (by omega : 0 < i+1) (by decide : 2 ≤ 5)).trans
      (Nat.le_mul_of_pos_left _ (by decide))
  rw [initial,Finset.card_map,Finset.card_univ,Fintype.card_fin,min_eq_left (hi.trans hp)]

end

/-! ## Unbounded polynomial budgets with a chosen internal set -/

section

local notation "Adv" k:arg d:arg =>
  advantage (native k) (dimension k) (publicSamples k) (fresh k) d

local notation "Sets" i:arg => Finset (Fin (dimension i))

def Eligible (D : ∀ i, ViewObserver i) :=
  ∀ᶠ i in atTop, ∃ T : Sets i, threshold i ≤ T.card ∧
    InsideRows.Access i T (D i) (IntervalBits.band i) (rows i)

theorem original (hl : Hard twoWidths) (P : Polynomial ℕ) (D : ∀ i, ViewObserver i)
    (hd : Small D P) (ha : Eligible D) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  apply InsideRows.security twoWidths twoWidths_fits hl P D hd
  filter_upwards [eventually_sizes,ha] with i hs hi
  obtain ⟨T,ht,hf⟩ := hi
  obtain ⟨hr,hg⟩ := legal i hs ht
  exact ⟨T,IntervalBits.band i,rows i,hr,hg,hf⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.InsideBudget
