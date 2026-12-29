import FormalProof4FHE.LWE.GSWOneCircularFreeSetProjection

/-! # Many usable sets for every stored observer within the gate budget -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.FreeSet
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open PrecisionGates (Positions Avoids heavy count_heavy)
open PrecisionBudget (span limit)

theorem sparse_edges {x a b l e m : ℕ} (hx : 8 ≤ x) (hl : 1 ≤ l)
    (hm : 8*m ≤ x) (hb : l * (x/4) ≤ b) (he : e*b ≤ a)
    (ha : 64*m*a ≤ l*x^3) : 8*m*(2*e+2*x) ≤ 2*x*(2*x) := by
  have hx' : l*x ≤ 8*b := by
    have hh := Nat.mul_le_mul_left l (show x ≤ 8*(x/4) by omega)
    nlinarith only [hh,hb]
  have ht : 64*m*e*(l*x) ≤ 8*(l*x^3) := by
    calc
      _ ≤ 64*m*e*(8*b) := Nat.mul_le_mul_left _ hx'
      _ = 8*(64*m*(e*b)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ he).trans ha)
  have hs : 8*m*e ≤ x*x := by
    apply le_of_mul_le_mul_right _ (show 0 < 8*(l*x) by positivity)
    nlinarith only [ht]
  nlinarith only [hs,Nat.mul_le_mul_right x hm]

section

variable (k : ℕ)
local notation "K" => (k+1)
local notation "L" => span k
local notation "d" => aux k
local notation "m" => amount k
local notation "B" => limit k

local notation "VSet" => Positions (dimension k) (width k)

def Fits (k b : ℕ) := 64*amount k*(b+1) ≤ span k * (k+1)^15

theorem sparse {b : ℕ} (hk : 4 ≤ k) (hm : m ≤ L) (hb : Fits k b)
    (V : VSet) (hv : V.card ≤ b+1) : Sparse (heavy V B) m := by
  have hx : 8 ≤ K^5 := by
    exact (show 8 ≤ 5^5 by decide).trans (Nat.pow_le_pow_left (by omega) 5)
  have hl : 1 ≤ L := Nat.le_log_of_pow_le (by decide) (by omega)
  have he : 8*m ≤ K^5 := by
    have hh : m ≤ K := hm.trans (Nat.log_lt_self 2 (Nat.succ_ne_zero k)).le
    rw [pow_succ]
    exact Nat.mul_le_mul ((by decide : 8 ≤ 5^4).trans (Nat.pow_le_pow_left (by omega) 4)) hh
  have hu := sparse_edges hx hl he (Nat.mul_le_mul_right (K^5/4) (Nat.le_succ L))
    ((count_heavy V B).trans hv) (by rw [← pow_mul]; exact hb)
  unfold Sparse
  simpa only [Switch.Slice.Partial.Graph.Owners.Combined.Active.size_eq] using! hu

theorem through (c : ℕ) : ∀ᶠ i in atTop, Fits i (c*(i+1)^15) := by
  filter_upwards [sparsity (64*(c+1))] with i hi
  unfold Fits
  have he := Nat.mul_le_mul_right ((i+1)^15) hi
  have hh : 1 ≤ (i+1)^15 := Nat.one_le_pow _ _ (by omega)
  nlinarith only [he,Nat.mul_le_mul_left (amount i) hh]

end

def Ready (i : ℕ) := 4 ≤ i ∧ 1 ≤ rounds i ∧ amount i ≤ span i

theorem ready : ∀ᶠ i in atTop, Ready i := by
  filter_upwards [eventually_ge_atTop 4,growing.eventually (eventually_ge_atTop 1),
    sparsity 1] with i hi hg hs
  exact ⟨hi,hg,by simpa using hs⟩

section

variable (k : ℕ)
local notation "K" => (k+1)
local notation "d" => aux k
local notation "m" => amount k
local notation "B" => limit k

local notation "Offer" => StoredParity.Circuit.View k → Bool
local notation "VSet" => Positions (dimension k) (width k)
local notation "S" => StoredParity.Circuit.wires k
local notation "µ" => (1/2:ℝ)^width (index k)

theorem supply_of_gates (hk : Ready k) {b : ℕ} (hb : Fits k b)
    {f : Offer} (hf : Builds S {f} b) :
    ∃ (V : VSet) (A : Finset (Finset (Fin (dimension k)))),
      PrecisionGates.reads (native k) (publicSamples k) f V ∧ A.Nonempty ∧
      (∀ x ∈ A, Avoids k x V) ∧
      ∀ t : Bits (dimension k), ProjectionTest.Energy k
        (fun x : A ↦ FreshSphere.flip t x.val) (fun _ ↦ ()) d µ := by
  obtain ⟨V,hv,hf⟩ := PrecisionGates.footprint _ _ hf
  let E := heavy V B
  let A := sets E m m
  have hs : K^m ≤ A.card := number E (sparse k hk.1 hk.2.2 hb V hv) (enough k hk.2.2) le_rfl
  have ha : A.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le (by positivity) hs)
  let _ : Nonempty A := ha.to_subtype
  exact ⟨V,A,hf,ha,fun _ hx ↦ ((mem_sets E).mp hx).2.2,fun t ↦
    energy k t (fun _ hx ↦ ((mem_sets E).mp hx).2.1) ((capacity k hk.2.1).trans hs)⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.FreeSet
