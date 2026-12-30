import FormalProof4FHE.LWE.GSWOneCircularSharedReadsSecurity
import FormalProof4FHE.LWE.GSWOneCircularGate128Security

/-! # Finite work and statistical bounds for the fresh GSW game -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.FiniteWork
open OracleComp
open scoped FormalProof4FHE
open GSWSelfKey Prediction Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit GSWStoredSecurityView
open GSWQuadraticPreimageGSW (StoredAdversary)
open FiniteBlock (Ordinary masking bias)
open ThinBatch (localCost totalCost)
open Switch.Slice.Partial.Graph.Gates.Unread (minimum)
open ConcreteBudget (coefficient required)

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "g" => native k
local notation "pub" => publicSamples k
local notation "S" => StoredParity.Circuit.wires k
local notation "offer" => ViewObserver k
local notation "Attack" => StoredAdversary (native k) (dimension k) (publicSamples k)

/-! ## Size constraints for the block condition -/

variable {d b z t : ℕ} {ε : ℝ}

/-- A block that passes the read criterion always fits in the key. -/
theorem fits (h : NativeSize.Limit k d b) : d ≤ N := by
  obtain ⟨m,hm,h⟩ := h
  rw [← Nat.mul_sub] at h
  have hd := Nat.le_mul_of_pos_left d hm
  by_contra! hh
  rw [Nat.sub_eq_zero_of_le (hh.le.trans hd),mul_zero,zero_mul] at h
  exact (Nat.not_lt_zero b) h

theorem smaller (h : NativeSize.Limit k d (b+1)) : NativeSize.Limit k d b := by
  obtain ⟨m,hm,h⟩ := h
  exact ⟨m,hm,(Nat.lt_succ_self b).trans h⟩

/-- Optimizing over the witness m cannot remove this necessary size
condition for the block criterion. -/
theorem size (hd : 0 < d) (h : NativeSize.Limit k d b) : 4*d*b < N^3 := by
  obtain ⟨m,hm,h⟩ := h
  rw [← Nat.mul_sub] at h
  have hm' : m*d ≤ N := by
    by_contra! hh
    rw [Nat.sub_eq_zero_of_le hh.le,mul_zero,zero_mul] at h
    exact (Nat.not_lt_zero b) h
  have sq (x y : ℕ) : 4*x*y ≤ (x+y)^2 := by
    zify
    nlinarith [sq_nonneg ((x:ℤ)-y)]
  calc
    _ < 4*d * (m*(N-m*d)*minimum k) := Nat.mul_lt_mul_of_pos_left h (by positivity)
    _ = (4*(m*d)*(N-m*d))*minimum k := by ring
    _ ≤ (m*d+(N-m*d))^2 * N :=
      Nat.mul_le_mul (sq _ _) (Nat.sub_le N k)
    _ = N^3 := by rw [Nat.add_sub_of_le hm',pow_succ N 2]

/-! ## An integer check with separate charges for the two games -/

/-- The block and correctness checks are independent of the bound
placed on ordinary binary LWE. The exponent z is a statistical margin. -/
structure Check (d b z : ℕ) : Prop where
  positive : 1 ≤ k
  budget : required k < 2^scale k
  inner : 0 < d
  block : NativeSize.Limit k d (b+1)
  statistics : coefficient k * 2^z ≤ 2^k

def charge (d b : ℕ) := totalCost k d (2*b+3)

theorem local_le : localCost k b ≤ charge k d b := by
  refine le_trans ?_ (Nat.le_add_left _ (ThinBatch.publicCost k d))
  unfold localCost
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (by omega)

theorem correct (hc : Check k d b z) : Operational.Correct k (fresh k) :=
  ConcreteBudget.correct k hc.positive hc.budget

theorem indCPA (hc : Check k d b z) (ht : charge k d b ≤ t)
    (hl : Ordinary k (fresh k) d t ε) (A : Attack) (ha : TwoStage.Bounded k A b) :
    bias k (fresh k) A ≤ ε + 1 / 2^z := by
  have h := SharedReads.indCPA k (fresh k) (ε := ε)
    (fun f hf ↦ hl f (hf.budget ht)) hc.block A ha
  exact h.trans (by linarith only [ConcreteBudget.small k hc.statistics])

theorem stored (hc : Check k d b z) (ht : localCost k b ≤ t)
    (hl : Ordinary k (fresh k) d t ε) (F : offer) (hf : Mixture S F b) :
    advantage g N pub (fresh k) F ≤ 2*ε + 1 / 2^z := by
  have h := ThinBatch.stored k (fresh k) (ε := ε)
    (fun f hg ↦ hl f (hg.budget ht)) (fits k hc.block) (smaller k hc.block) F hf
  have hm : 0 ≤ masking k := by unfold masking; positivity
  exact h.trans (by linarith only [ConcreteBudget.small k hc.statistics,hm])

theorem family (hc : Check k d b z) (ht : charge k d b ≤ t)
    (hl : Ordinary k (fresh k) d t ε) :
    Operational.Correct k (fresh k) ∧
    (∀ A : Attack, TwoStage.Bounded k A b → bias k (fresh k) A ≤ ε + 1 / 2^z) ∧
    (∀ F : offer, Mixture S F b → advantage g N pub (fresh k) F ≤ 2*ε + 1 / 2^z) :=
  ⟨correct k hc,indCPA k hc ht hl,stored k hc ((local_le k).trans ht) hl⟩

/-! ## Reducing the original example's LWE budget -/

theorem upgrade {d b t z : ℕ} (h : ConcreteBudget.Check k d b t z) :
    Check k d b z := by
  have hu := Nat.mul_le_mul_right (2*d) (show b+1 ≤ 2*b+3 by omega)
  exact ⟨h.positive,h.budget,h.inner,
    IntervalDepth.enough k h.inner h.fits (hu.trans_lt h.gates),h.statistics⟩

/-- At the initial parameter, direct compilation lowers the ordinary
LWE gate budget while keeping the same sampler and statistical margin. -/
theorem initial_cost :
    charge Gate128.index 8192 (2^128) ≤ 2^170 ∧
    localCost Gate128.index (2^128) ≤ 2^148 := by
  decide +kernel

theorem initial {ε : ℝ} (hl : Ordinary Gate128.index (fresh Gate128.index) 8192 (2^170) ε) :
    Operational.Correct Gate128.index (fresh Gate128.index) ∧
    (∀ A : StoredAdversary (native Gate128.index) (dimension Gate128.index)
      (publicSamples Gate128.index), TwoStage.Bounded Gate128.index A (2^128) →
        bias Gate128.index (fresh Gate128.index) A ≤ ε + 1 / 2^643) ∧
    (∀ F : ViewObserver Gate128.index,
      Mixture (StoredParity.Circuit.wires Gate128.index) F (2^128) →
      advantage (native Gate128.index) (dimension Gate128.index) (publicSamples Gate128.index)
        (fresh Gate128.index) F ≤ 2*ε + 1 / 2^643) :=
  family Gate128.index (upgrade _ Gate128.check) initial_cost.1 hl

end

end FormalProof4FHE.LWE.GSWOneCircular.FiniteWork
