import FormalProof4FHE.LWE.GSWOneCircularPairSupplyEnough

/-! # A bound on repeated labels with room for exceptional pairs -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PairSupply
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit hiding combine
open StoredParity.Circuit.Correction hiding fixed
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open FreeSet (amount)
open PrecisionBudget (span)
open PairDirections (Direction)

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "K" => (k+1)
local notation "L" => PrecisionBudget.span k
local notation "m" => amount k
local notation "Rows" => Finset (Fin (dimension k))
local notation "I" => Fin (dimension k)
local notation "pairs" => Fin (dimension k) × Fin (dimension k)
local notation "Coord" => Fin (dimension k) × Fin (dimension k) → Fin (dimension k)
local notation "Links" => Finset (Fin (dimension k) × Fin (dimension k))
local notation "allp" => dimension k * (dimension k - 1)

def Capacity (D : offer) (E : Equiv.Perm (Ks)) (a : Coord) (B : Links) :=
  B.card*m^2 ≤ K^10 ∧
  (∀ j : I, (Finset.univ.filter fun p : pairs ↦ a p = j).card ≤ K^7) ∧
  ∀ p : pairs, p.1 ≠ p.2 → p ∉ B → Direction k D E p (a p)

def stopped (a : Coord) (U : Rows) : Links :=
  U.biUnion fun j ↦ Finset.univ.filter fun p : pairs ↦ a p = j

theorem lower (hk : 1 ≤ k) : 3*K^10 ≤ (allp) := by
  have he : 2 ≤ K^5 :=
    (show 2 ≤ K^1 by rw [pow_one]; omega).trans
      (Nat.pow_le_pow_right (by omega) (by decide))
  rw [Switch.Slice.Partial.Graph.Owners.Combined.Active.size_eq,
    Nat.mul_sub_left_distrib,mul_one]
  have hh : K^10 = (K^5)^2 := by ring
  rw [hh]
  exact Nat.le_sub_of_add_le (by nlinarith only [Nat.mul_le_mul_right (K^5) he])

theorem charge (hk : 1 ≤ k) (hl : 2*L^2 ≤ K) (hm : m^2 ≤ L)
    {b t : ℕ} (hb : b*m^2 ≤ K^10) (ht : t ≤ K^2*L*K^7) :
    2*(b+t)*m^2 ≤ (allp) := by
  have hh : 2*t*m^2 ≤ K^10 := by
    calc
      _ ≤ 2*(K^2*L*K^7)*L := Nat.mul_le_mul (Nat.mul_le_mul_left _ ht) hm
      _ = 2*L^2*K^9 := by ring
      _ ≤ K*K^9 := Nat.mul_le_mul_right _ hl
      _ = _ := by ring
  exact le_trans (by nlinarith only [hb,hh]) (lower k hk)

theorem enough (hk : 1 ≤ k) (hl : 2*L^2 ≤ K) (hm : m^2 ≤ L)
    {D : offer} {E : Equiv.Perm (Ks)} {a : Coord} {B : Links} (h : Capacity k D E a B) :
    Enough k D E := by
  obtain ⟨hb,ha,hd⟩ := h
  intro U hu
  have ht : (stopped k a U).card ≤ K^2*L*K^7 := by
    refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun j _ ↦ ha j).trans ?_)
    rw [Finset.sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ hu
  refine ⟨B ∪ stopped k a U,?_,fun p hp he ↦ ?_⟩
  · exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Finset.card_union_le _ _)))
      (charge k hk hl hm hb ht)
  simp only [Finset.mem_union,not_or] at he
  refine ⟨a p,fun hu' ↦ he.2 ?_,hd p hp he.1⟩
  exact Finset.mem_biUnion.mpr
    ⟨_,hu',Finset.mem_filter.mpr ⟨Finset.mem_univ p,rfl⟩⟩

end

theorem room : ∀ᶠ i in atTop, 2*(span i)^2 ≤ i+1 := by
  have hg : Tendsto span atTop atTop := tendsto_atTop_mono
    (fun _ ↦ Nat.log_le_self _ _) FreeSet.growing
  filter_upwards [hg.eventually (eventually_polynomial_lt (2 * Polynomial.X^2))] with i hi
  refine le_trans ?_ (Nat.pow_log_le_self 2 (Nat.succ_ne_zero i))
  simpa only [Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_pow,Polynomial.eval_X]
    using! hi.le

end FormalProof4FHE.LWE.GSWOneCircular.PairSupply
