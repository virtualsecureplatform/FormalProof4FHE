import FormalProof4FHE.LWE.GSWOneCircularPrecisionGatesSecurity

/-! # A logarithmic gain in the gate threshold -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.PrecisionGates
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix
  (atRoot smaller square_bound poly_mono index_negligible)
open NativeBlock (Price Apart Consistent shortfall)
open NativeInterior (outside outside_fixed outside_offset tagged)
open NativeMeasure (law real_law zero_law)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open Switch.Slice.Partial.Graph.Gates (independent)
open Tangent.Clique.Direct.Reorder.Block.Fixed

open Switch.Slice (whole)
open PrecisionBudget (Uses Thin limit)
open NativeParity (offset offset_run)
open NativePublic (run)
open NativePatch (patch)
open StoredParity.Circuit.Correction

section

open PrecisionBudget (span quota)
open Switch.Slice.Partial.Graph.Owners.Combined.Active (size_eq)

variable (k : ℕ)
local notation "N" => dimension k
local notation "κ" => k+1
local notation "D" => (k+1)^5
local notation "L" => PrecisionBudget.span k+1

theorem division (x d : ℕ) (hd : 0 < d) (hx : d ≤ x) :
    x ≤ 2*d*(x/d) := by
  have hm := Nat.div_pos hx hd
  have ht := Nat.le_mul_of_pos_right d hm
  have hh := Nat.mod_add_div x d
  have hr := Nat.mod_lt x hd
  rw [mul_assoc]
  omega

theorem sufficient (hk : 1 ≤ k) {d b : ℕ} (hd : 0 < d) (hx : d ≤ D)
    (hb : 16*d*b < L * (k+1)^15) : Limit k d b := by
  let m := D/d
  have hh : D ≤ 2*d*m := division D d hd hx
  have hq : D ≤ 2*4*quota k :=
    division D 4 (by decide) ((show 4 ≤ 2^5 by decide).trans (Nat.pow_le_pow_left (by omega) _))
  have ht : m*D ≤ m*N - m*(m*d) := by
    rw [← Nat.mul_sub,size_eq]
    have he : m*d ≤ D := Nat.div_mul_le_self _ _
    exact Nat.mul_le_mul_left _ (by omega)
  refine ⟨m,Nat.div_pos hx hd,lt_of_lt_of_le ?_ (Nat.mul_le_mul_right (limit k) ht)⟩
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (16*d))
  refine hb.trans_le ?_
  calc
    _ = L * (D*(D*D)) := by ring
    _ ≤ L * ((2*d*m)*(D*(2*4*quota k))) := by gcongr
    _ = _ := by unfold PrecisionBudget.limit; ring

theorem threshold (d : ℕ → ℕ) (hd : ∀ i, d i ≤ dimension i) (hl : Hard d) (P : Polynomial ℕ)
    (f : ∀ i, ViewObserver i) (hf : Small f P)
    (h : ∀ᶠ i in atTop, 0 < d (atRoot i) ∧ d (atRoot i) ≤ (i+1)^5 ∧
      16*d (atRoot i)*P.eval i < (span i+1)*(i+1)^15) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (f i))) := by
  apply gates d hd hl P f hf
  filter_upwards [h,eventually_ge_atTop 1] with i hi hk
  exact sufficient i hk hi.1 hi.2.1 hi.2.2

open Switch.Slice.Partial.Graph.Gates.Unread (minimum)

theorem improve (hk : 1 ≤ k) {b r d : ℕ} (hr : 16*b < L*r)
    (h : NativeSize.Limit k d (r-1)) : Limit k d b := by
  obtain ⟨m,hm,hh⟩ := h
  let A := m*N - m*(m*d)
  have hx : r ≤ A * minimum k := by unfold A; omega
  have hu : minimum k ≤ 16*quota k := by
    rw [minimum,size_eq]
    have := division D 4 (by decide)
      ((show 4 ≤ 2^5 by decide).trans (Nat.pow_le_pow_left (by omega) _))
    unfold quota
    omega
  refine ⟨m,hm,?_⟩
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le 16)
  refine hr.trans_le ?_
  calc
    L*r ≤ L*(A * minimum k) := Nat.mul_le_mul_left _ hx
    _ ≤ L*(A*(16*quota k)) := by gcongr
    _ = 16*(A * PrecisionBudget.limit k) := by unfold PrecisionBudget.limit; ring

theorem native_rate (hl : Hard dimension) (P : Polynomial ℕ) (f : ∀ i, ViewObserver i)
    (hf : Small f P)
    (h : ∀ᶠ i in atTop, 16*P.eval i < (span i + 1) * NativeInterior.rate i) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (f i))) := by
  apply gates dimension (fun _ ↦ le_rfl) hl P f hf
  filter_upwards [h,eventually_ge_atTop 9] with i hi hk
  apply improve i (by omega) hi
  apply NativeInterior.enough i hk
  exact Nat.sub_lt (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hi)) (by decide)

theorem cubic_rate (hl : Hard cubic) (P : Polynomial ℕ) (f : ∀ i, ViewObserver i)
    (hf : Small f P)
    (h : ∀ᶠ i in atTop, 16*P.eval i < (span i + 1) * NativeSize.rate i) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (f i))) := by
  apply gates cubic fits hl P f hf
  filter_upwards [h,eventually_ge_atTop 9] with i hi hk
  apply improve i (by omega) hi
  apply NativeSize.enough i hk
  exact Nat.sub_lt (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hi)) (by decide)

end

end FormalProof4FHE.LWE.GSWOneCircular.PrecisionGates
