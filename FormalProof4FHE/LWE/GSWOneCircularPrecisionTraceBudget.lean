import FormalProof4FHE.LWE.GSWOneCircularPrecisionTraceSigned

/-! # Polynomial bounds for adaptive reads on accepting paths -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.PrecisionTrace
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix
  (atRoot)
open NativeBlock (Price shortfall)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open Tangent.Clique.Direct.Reorder.Block.Fixed

open Switch.Slice (whole)
open PrecisionBudget (limit)
open NativeParity (offset)
open NativePatch (patch)

open PrecisionMass (Parts)
open PrecisionGates (Positions atPair heavy Avoids active_tag)
open NativeParity (accept)
open NativeLibrary (Free Sparse first library first_free)
open DigitSchedule (Cheap keep keep_size gates pieces partition pieces_bound)

/-! ## Total mask bits on each accepting path -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "B" => PrecisionBudget.limit k
local notation "S" => StoredParity.Circuit.wires k

open PrecisionBudget (span quota)
open DigitSlice (Observers Secure)
open Switch.Slice.Partial.Graph.Owners.Combined.Active (size_eq)
local notation "L" => (span k + 1)
local notation "Fn" => StoredParity.Circuit.View k → Bool

theorem positive (hk : 1 ≤ k) : 0 < B := by
  unfold PrecisionBudget.limit quota
  have hx : 4 ≤ (k+1)^5 := (show 4 ≤ 2^5 by decide).trans (Nat.pow_le_pow_left (by omega) _)
  exact Nat.mul_pos (Nat.succ_pos _) (Nat.div_pos hx (by decide))

theorem enough (hk : 1 ≤ k) {d t : ℕ} (h : 16*t*d^2 ≤ L * (k+1)^15) :
    2 * t * d.choose 2 ≤ Nat.choose N 2 * B := by
  have hm : DigitSchedule.limit k + 1 ≤ 16*quota k := by
    have ht := PrecisionGates.division ((k+1)^5) 4 (by decide)
      ((show 4 ≤ 2^5 by decide).trans (Nat.pow_le_pow_left (by omega) _))
    rw [DigitSchedule.limit,size_eq]
    have hx : 4 ≤ (k+1)^5 := (show 4 ≤ 2^5 by decide).trans (Nat.pow_le_pow_left (by omega) _)
    unfold quota
    omega
  have hu : 2 * t * d.choose 2 ≤ t*d^2 := by
    rw [mul_comm 2 t,mul_assoc,Nat.choose_two_right,sq]
    exact Nat.mul_le_mul_left t ((Nat.mul_div_le _ 2).trans
      (Nat.mul_le_mul_left d (Nat.sub_le d 1)))
  apply le_of_mul_le_mul_left _ (by decide : 0 < 16)
  calc
    _ ≤ 16*(t*d^2) := Nat.mul_le_mul_left _ hu
    _ ≤ L * (k+1)^15 := by rwa [← mul_assoc]
    _ ≤ L * (Nat.choose N 2 * (16*quota k)) :=
      Nat.mul_le_mul_left _ ((DigitSchedule.capacity k).2.trans (Nat.mul_le_mul_left _ hm))
    _ = _ := by unfold PrecisionBudget.limit; ring

/-- Each realization of the coins can have a different collection of paths.
We need polynomial circuits only for the final decision and each heavy flag. -/
def Total (n r t : ℕ) (F : ViewObserver k) :=
  ∃ (I : Type) (_ : Fintype I) (w : I → ℝ) (f : I → (Fn)),
    (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
    (∀ i, Builds S {f i} n ∧ ∃ V, Follows k (f i) V ∧
      (∀ x, f i x = true → (V x).card ≤ t) ∧ Cheap k (marks k V) r) ∧
    ∀ X, Sketch.accept (F X) = ∑ i, w i * Sketch.accept (pure (f i X))

theorem permitted (hk : 1 ≤ k) {d t n r : ℕ} (h : 16*t*d^2 ≤ L * (k+1)^15)
    (F : ViewObserver k) (ht : Total k n r t F) : Expansion k d n r 1 F 0 := by
  obtain ⟨I,hI,w,f,hw,hs,hf,he⟩ := ht
  refine mixture k d n r F w f hw hs ?_ he
  intro i
  obtain ⟨hi,V,hu,hv,hc⟩ := hf i
  refine ⟨hi,V,hu,fun x hx ↦ sparse_of_total k _ (positive k hk) ?_,hc⟩
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hv x hx))).trans (enough k hk h)

end

/-! ## Degrees ten, twelve and thirteen for the adaptive read count -/

section

open PrecisionBudget (span)
open DigitSlice (Observers Secure)
open PrecisionGates (twoWidths twoWidths_fits at_root)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (grows)

theorem threshold (d : ℕ → ℕ) (hd : ∀ i, d i ≤ dimension i) (hs : ∀ᶠ i in atTop, 2 ≤ d i)
    (hl : Hard d) (P J : Polynomial ℕ) (F : Observers)
    (h : ∀ᶠ i in atTop, ∃ t, 16*t*d (atRoot i)^2 ≤ (span i+1)*(i+1)^15 ∧
      Total i (P.eval i) (J.eval i) t (F i)) : Secure fresh F := by
  apply family d hd hs hl
  refine ⟨P,J,1,fun _ ↦ 0,?_,?_⟩
  · simp only [ENNReal.ofReal_zero]
    intro a
    simp only [mul_zero]
    exact tendsto_const_nhds
  filter_upwards [h,eventually_ge_atTop 1] with i hi hk
  obtain ⟨t,ht,hf⟩ := hi
  rw [Polynomial.eval_one]
  exact permitted i hk ht _ hf

def Degree (j : ℕ) (F : Observers) :=
  ∃ P J T : Polynomial ℕ, T.natDegree ≤ j ∧
    ∀ᶠ i in atTop, Total i (P.eval i) (J.eval i) (T.eval i) (F i)

theorem degree (d : ℕ → ℕ) (hd : ∀ i, d i ≤ dimension i) (hs : ∀ᶠ i in atTop, 2 ≤ d i)
    (hl : Hard d) {C a j : ℕ} (hC : ∀ᶠ i in atTop, d i ≤ C*(i+1)^a)
    (hj : j+a = 15) (F : Observers) (h : Degree j F) : Secure fresh F := by
  obtain ⟨P,J,T,hT,ht⟩ := h
  apply threshold d hd hs hl P J
  let c := 16 * T.eval 1 * C^2 * 9^a
  filter_upwards [ht,grows.eventually hC,eventually_ge_atTop 9,eventually_ge_atTop (2^c)]
    with i hi hh hk hc
  have hu : c ≤ span i+1 := Nat.le_succ_of_le
    (Nat.le_log_of_pow_le (by decide) (hc.trans (Nat.le_succ i)))
  refine ⟨T.eval i,?_,hi⟩
  calc
    _ ≤ 16*(T.eval 1*(i+1)^j) * (C*(atRoot i+1)^a)^2 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Operational.growth_bound _ hT _))
        (Nat.pow_le_pow_left hh _)
    _ = 16*T.eval 1*C^2 * (i+1)^j * ((atRoot i+1)^2)^a := by
      rw [mul_pow,← pow_mul,← pow_mul,show a*2 = 2*a by omega]
      ring
    _ ≤ 16*T.eval 1*C^2 * (i+1)^j * (9*(i+1))^a :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (at_root i hk) _)
    _ = c*(i+1)^15 := by unfold c; rw [← hj,pow_add,mul_pow]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ hu

theorem native_degree (hl : Hard dimension) (F : Observers) (h : Degree 10 F) :
    Secure fresh F := by
  refine degree dimension (fun _ ↦ le_rfl) (Eventually.of_forall dimension_ge) hl
    (C := 2) (a := 5) ?_ rfl F h
  exact Eventually.of_forall fun i ↦
    (Switch.Slice.Partial.Graph.Owners.Combined.Active.size_eq i).le

theorem cubic_degree (hl : Hard cubic) (F : Observers) (h : Degree 12 F) :
    Secure fresh F := by
  refine degree cubic fits ?_ hl (C := 1) (a := 3)
    (Eventually.of_forall fun i ↦ by simp [cubic]) rfl F h
  filter_upwards [eventually_ge_atTop 1] with i hi
  exact (show 2 ≤ 2^3 by decide).trans (Nat.pow_le_pow_left (by omega) _)

theorem twoWidths_degree (hl : Hard twoWidths) (F : Observers) (h : Degree 13 F) :
    Secure fresh F := by
  refine degree twoWidths twoWidths_fits ?_ hl (C := 2) (a := 2)
    (Eventually.of_forall fun _ ↦ le_rfl) rfl F h
  exact Eventually.of_forall fun i ↦ Nat.le_mul_of_pos_right _ (by positivity)

end

end FormalProof4FHE.LWE.GSWOneCircular.PrecisionTrace
