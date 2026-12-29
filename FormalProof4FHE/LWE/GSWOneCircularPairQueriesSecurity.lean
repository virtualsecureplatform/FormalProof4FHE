import FormalProof4FHE.LWE.GSWOneCircularPairQueriesReader

/-! # Query depth bounds for full fresh GSW views -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PairQueries
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open IntervalCover (noise)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open CubeBlock (Fits)
open PairBalance (test)
open FreeSet (aux)
open DigitSlice (Observers)

/-! ## Space for near-linear depth and small blocks -/

section

open PrecisionBudget (span)
open SeedBudget (extra)
open FreeSet (rounds)
open CubeBlock (labels)
open Switch.Slice.Partial.Graph.Owners.Combined.Active (size_eq)
section
variable (k : ℕ)
local notation "N" => dimension k
local notation "L" => span k
local notation "R" => rounds k
local notation "w" => width (FreeSet.index k)

def margin (r : ℕ) := r+4+labels k+w

theorem enough {r n b : ℕ} (h : 4^(r+1) * (b + margin k r) ≤ n) : Fits k n r b 0 := by
  rw [Fits,NativeCube.Room,← mul_pow,show (2:ℕ)*2=4 by decide]
  unfold margin at h
  exact le_trans (Nat.mul_le_mul_left _ (by omega)) h

theorem bits (hr : 1 ≤ R) : labels k ≤ 96*L^2*R^2 := by
  have hn : N ≠ 0 := by rw [size_eq]; positivity
  have he : Nat.log 2 N + 1 ≤ 5*L+7 := Nat.log_lt_of_lt_pow hn (SeedBudget.sizeBound k)
  have hl : 1 ≤ L := hr.trans (Nat.log_le_self _ _)
  unfold labels FreeSet.aux
  exact (Nat.mul_le_mul (show Nat.log 2 N + 1 ≤ 12*L by omega)
    (Nat.mul_le_mul_left _ (FreeSet.above k hr))).trans_eq (by ring)

theorem space (hr : 1 ≤ R) {r : ℕ} (hd : r+4 ≤ 28 * L^2*R^2) : margin k r ≤ extra k := by
  have hw : w ≤ 4*L^2*R^2 := by
    rw [mul_assoc]
    exact (FreeSet.above k hr).trans (Nat.mul_le_mul_left _
      (Nat.mul_le_mul (Nat.le_self_pow (by decide) _) (Nat.le_self_pow (by decide) _)))
  unfold margin extra
  linarith only [hd,hw,bits k hr]

end

theorem extra_small (a : ℕ) : ∀ᶠ i in atTop, a * extra i ≤ i := by
  filter_upwards [show ∀ᶠ k in atTop, a * (128 * (span k)^4) < 2^(span k) by
      have hg : Tendsto span atTop atTop := tendsto_atTop_mono
        (fun i ↦ Nat.log_le_self _ _) FreeSet.growing
      filter_upwards [hg.eventually (eventually_polynomial_lt
        (Polynomial.C a * (128 * Polynomial.X^4)))] with i hi
      simpa only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_ofNat,
        Polynomial.eval_pow,Polynomial.eval_X] using! hi] with k he
  have hl : extra k ≤ 128 * (span k)^4 := by
    unfold extra
    rw [mul_assoc,show (4:ℕ) = 2+2 by decide,pow_add]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.log_le_self _ _) _))
  exact Nat.le_of_lt_succ (((Nat.mul_le_mul_left _ hl).trans_lt he).trans_le
    (Nat.pow_log_le_self _ (Nat.succ_ne_zero k)))

theorem fixed (r : ℕ) : ∀ᶠ i in atTop, margin i r ≤ extra i := by
  filter_upwards [FreeSet.growing.eventually (eventually_ge_atTop (r+4))] with i hi
  have hr : 1 ≤ rounds i := by omega
  have hl : 1 ≤ span i := hr.trans (Nat.log_le_self _ _)
  exact space i hr (hi.trans ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans
    (Nat.le_mul_of_pos_left _ (by positivity))))

theorem fraction (r c : ℕ) (hc : 4^(r+1) < c) :
    ∀ᶠ i in atTop, Fits i (dimension i) r (dimension i / c) 0 := by
  let A := 4^(r+1)
  filter_upwards [fixed r,extra_small (c*A)] with i hh hm
  have hi : i ≤ dimension i := by
    rw [size_eq]
    exact (Nat.le_succ i).trans ((Nat.le_self_pow (by decide : 5 ≠ 0) _).trans
      (Nat.le_mul_of_pos_left _ (by decide)))
  apply enough i
  refine Nat.le_of_mul_le_mul_left ?_ (show 0 < c from (Nat.zero_le _).trans_lt hc)
  calc
    _ = A * (c * (dimension i / c)) + c*A*margin i r := by unfold A; ring
    _ ≤ A * dimension i + dimension i := Nat.add_le_add
      (Nat.mul_le_mul_left A (Nat.mul_div_le _ _)) ((Nat.mul_le_mul_left _ hh).trans (hm.trans hi))
    _ = (A+1) * dimension i := by rw [add_mul,one_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ hc

theorem growing : ∀ᶠ i in atTop, Fits i (dimension i) (2*span i) ((i+1)/4) 0 := by
  filter_upwards [FreeSet.ready,extra_small 4] with i hr he
  have hR : 1 ≤ rounds i := hr.2.1
  have hL : 1 ≤ span i := hR.trans (Nat.log_le_self _ _)
  have hm : margin i (2*span i) ≤ extra i := by
    refine space i hR ?_
    have hh : span i ≤ span i ^ 2 * rounds i ^ 2 :=
      (Nat.le_self_pow (by decide) _).trans (Nat.le_mul_of_pos_right _ (by positivity))
    rw [mul_assoc]
    omega
  apply enough
  rw [pow_succ,pow_mul,show (4:ℕ)^2 = 2^4 by decide,← pow_mul,mul_comm 4,pow_mul,
    mul_assoc,size_eq,pow_succ (i+1) 4,mul_left_comm 2]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left
    (Nat.pow_log_le_self _ (Nat.succ_ne_zero i)) _) (by omega)

end

/-! ## Security for adaptive XORs over all pairs -/

section

open PrecisionBudget (span)

def full (k : ℕ) : Fin (dimension k) ⊕ Fin 0 ≃ Fin (dimension k) := finSumFinEquiv

theorem coordinates (k : ℕ) (i : Fin (dimension k)) : full k (.inl i) = i := by
  rw [full,finSumFinEquiv_apply_left]
  rfl

theorem reference (k : ℕ) (p : Fin (dimension k) × Fin (dimension k))
    (X : HelperEntropy.Observation k) : pair (full k) p X = X.2 (PairMarkers.first k p.1 p.2) := by
  rw [pair,coordinates,coordinates]
  rfl

def Bounded (k : ℕ) (F : ViewObserver k) :=
  ∃ (n u : ℕ) (e : Fin n ⊕ Fin u ≃ Fin (dimension k)) (r b : ℕ),
    Fits k n r b 0 ∧ Reader e r b (test k F)

variable (hl : OuterLWE.Secure FreeSet.index aux) (P : Polynomial ℕ)
    (F : Observers) (hf : Small F P)

include hl hf in
theorem secure (h : ∀ᶠ i in atTop, Bounded i (F i)) :
    DigitSlice.Secure noise F := by
  apply CubeBlock.secure hl P F hf
  filter_upwards [h] with i hi
  obtain ⟨_,_,e,_,_,hr,hh⟩ := hi
  exact within e hr hh

include hl hf in
theorem whole {r b : ℕ → ℕ}
    (hr : ∀ᶠ i in atTop, Fits i (dimension i) (r i) (b i) 0)
    (h : ∀ᶠ i in atTop, Reader (full i) (r i) (b i) (test i (F i))) :
    DigitSlice.Secure noise F := by
  apply secure hl P F hf
  filter_upwards [hr,h] with i hi hu
  exact ⟨_,_,full i,_,_,hi,hu⟩

include hl hf in
theorem pairs (h : ∀ᶠ i in atTop, Reader (full i) 2 (dimension i / 65) (test i (F i))) :
    DigitSlice.Secure noise F :=
  whole hl P F hf (r := fun _ ↦ 2) (b := fun i ↦ dimension i / 65) (fraction 2 65 (by decide)) h

include hl hf in
theorem increasing (h : ∀ᶠ i in atTop, Reader (full i) (2*span i) ((i+1)/4) (test i (F i))) :
    DigitSlice.Secure noise F :=
  whole hl P F hf (r := fun i ↦ 2*span i) (b := fun i ↦ (i+1)/4) growing h

include hl in
theorem family :
    Operational.Reusable noise ∧
    ∀ (Q : Polynomial ℕ) (D : Observers), Small D Q →
      (∀ᶠ i in atTop, Reader (full i) 2 (dimension i / 65) (test i (D i))) →
        DigitSlice.Secure noise D :=
  ⟨Operational.interval_correct,pairs hl⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.PairQueries
