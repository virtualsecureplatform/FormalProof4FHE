import FormalProof4FHE.LWE.GSWOneCircularIntervalTracePartition

/-! # Stored interval security with adaptive mask reads near degree fifteen -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.IntervalTrace
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

open NativeBlock (Price shortfall)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open Tangent.Clique.Direct.Reorder.Block.Fixed

open NativeParity (offset)
open NativePatch (patch)

open PrecisionGates (Positions Avoids)
open NativeLibrary (Sparse library)
open DigitSchedule (Cheap keep keep_size gates pieces partition pieces_bound)

open IntervalFifteen (restoration restoration_small)
open PrecisionTrace (Follows marks path parts follows_keep safe_keep Expansion Bounded)
open IntervalCover (noise radiusAt)
open NativeInterior (outside outside_offset)
open IntervalDepth (law)
open NativeParity (offset_run)
open NativePublic (run)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open DigitSlice (Observers Secure)
open PrecisionBudget (span)

open IntervalDepth (Valid)
open PrecisionTrace (Degree Total)

theorem family {D : ℕ → ℕ} (hd : Valid D) (F : Observers) (h : Bounded D F) :
    Secure noise F := by
  obtain ⟨P,J,M,ε,hε,ht⟩ := h
  obtain ⟨δ,hδ,hu⟩ := hd.priced (queryPoly (gates P J)) 1
  have he := scaled M (scaled pieces (negligible_ofReal_add
    (negligible_ofReal_add restoration_small hδ) hδ))
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add (negligible_ofReal_add he hε) hε)
  filter_upwards [ht,hd.grows.eventually (eventually_ge_atTop 2),hu,hd.small 1,eventually_ge_atTop 48]
    with i hi hn hv hf hk
  rw [Polynomial.eval_one] at hv
  have hx : D i ≤ dimension i := by
    rw [pow_one] at hf
    rw [Switch.Slice.Partial.Graph.Owners.Combined.Active.size_eq]
    have hh : i+1 ≤ (i+1)^5 := Nat.le_self_pow (by decide) _
    omega
  exact ENNReal.ofReal_le_ofReal (expand i hk P J hn hx hv.2 hv.1 _ hi)

theorem threshold {D : ℕ → ℕ} (hd : Valid D) (P J : Polynomial ℕ) (F : Observers)
    (h : ∀ᶠ i in atTop, ∃ t, 16*t*D i^2 ≤ (span i+1)*(i+1)^15 ∧
      Total i (P.eval i) (J.eval i) t (F i)) : Secure noise F := by
  apply family hd
  refine ⟨P,J,1,fun _ ↦ 0,?_,?_⟩
  · simp only [ENNReal.ofReal_zero]
    intro a
    simp only [mul_zero]
    exact tendsto_const_nhds
  filter_upwards [h,eventually_ge_atTop 1] with i hi hk
  obtain ⟨t,ht,hf⟩ := hi
  rw [Polynomial.eval_one]
  exact PrecisionTrace.permitted i hk ht _ hf

theorem near (hl : Hard dimension) (P J : Polynomial ℕ) (a : ℕ) (ha : 0 < a) (F : Observers)
    (h : ∀ᶠ i in atTop, ∃ t, t^a * i ≤ ((i+1)^15)^a ∧
      Total i (P.eval i) (J.eval i) t (F i)) : Secure noise F := by
  obtain ⟨D,hd⟩ := IntervalDepth.growing hl
  apply threshold hd P J
  filter_upwards [h,hd.small (4*a),hd.grows.eventually (eventually_ge_atTop 1)]
    with i hi hs hu
  obtain ⟨t,ht,hf⟩ := hi
  refine ⟨t,le_trans ?_ (Nat.le_mul_of_pos_left _ (Nat.succ_pos (span i))),hf⟩
  apply (Nat.pow_le_pow_iff_left ha.ne').mp
  have he : 16*t*D i^2 ≤ t*(2*D i)^4 := by
    rw [mul_pow]
    have hh := Nat.pow_le_pow_right hu (show 2 ≤ 4 by decide)
    nlinarith only [Nat.mul_le_mul_left t hh]
  refine (Nat.pow_le_pow_left he _).trans ?_
  rw [mul_pow,← pow_mul]
  exact (Nat.mul_le_mul_left _ hs).trans ht

theorem degree_fourteen (hl : Hard dimension) (F : Observers) (h : Degree 14 F) :
    Secure noise F := by
  obtain ⟨P,J,T,hT,ht⟩ := h
  apply near hl P J 2 (by decide)
  filter_upwards [ht,eventually_ge_atTop ((T.eval 1)^2)] with i hi hc
  refine ⟨T.eval i,?_,hi⟩
  calc
    _ ≤ (T.eval 1*(i+1)^14)^2 * i :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Operational.growth_bound _ hT _) _)
    _ = T.eval 1^2 * i * (i+1)^28 := by ring
    _ ≤ (i+1)*(i+1)*(i+1)^28 := by gcongr <;> omega
    _ = _ := by ring

end FormalProof4FHE.LWE.GSWOneCircular.IntervalTrace
