import FormalProof4FHE.LWE.GSWOneCircularPackingDegreeSupport

/-! # Near-linear orders in the dimension and the unrestricted remainder -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PackingDegree
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open ActiveSet (Full)
open IntervalCover (noise)
open DigitSlice (Observers)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open FreeSet (aux rounds)
open PrecisionBudget (span)

open CliquePacking (blockSize scoreGap)

/-! ## Nearly linear interaction order at the native dimension -/

section
variable {r : ℕ → ℕ}

def Range (r : ℕ → ℕ) :=
  ∀ᶠ i in atTop, 8*(r i + 1)^2*(blockSize i)^3 ≤ (i+1)^10

def divisor (k : ℕ) := 4096 * (rounds k)^3 * (Nat.log 2 (rounds k) + 1)^2

theorem square (k : ℕ) : 8 * (blockSize k)^3 ≤ (divisor k)^2 := by
  let c := Nat.log 2 (rounds k) + 1
  have he : c^3 ≤ c^4 := Nat.pow_le_pow_right (by unfold c; omega) (by decide)
  change 8 * (4 * (32 * (rounds k)^2 * c))^3 ≤ (4096 * (rounds k)^3 * c^2)^2
  calc
    _ = (4096 * (rounds k)^3)^2 * c^3 := by ring
    _ ≤ (4096 * (rounds k)^3)^2 * c^4 := Nat.mul_le_mul_left _ he
    _ = _ := by ring

theorem small (b : ℕ) : ∀ᶠ i in atTop, b * divisor i ≤ span i := by
  filter_upwards [FreeSet.growing.eventually
    (eventually_polynomial_lt (Polynomial.C b * (4096 * Polynomial.X^5))),
      FreeSet.growing.eventually (eventually_ge_atTop 1)] with i hi hr
  have hh : span i ≠ 0 := by
    intro h
    simp [rounds,h] at hr
  have ht : Nat.log 2 (rounds i)+1 ≤ rounds i := Nat.log_lt_self 2 (by omega)
  calc
    _ ≤ b * (4096 * (rounds i)^3 * (rounds i)^2) := by unfold divisor; gcongr
    _ = b * (4096 * (rounds i)^5) := by ring
    _ ≤ 2^(rounds i) := by
      simpa only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_ofNat,
        Polynomial.eval_pow,Polynomial.eval_X] using hi.le
    _ ≤ _ := Nat.pow_log_le_self 2 hh

theorem of_divisor (h : ∀ᶠ i in atTop, (r i+1) * divisor i ≤ (i+1)^5) : Range r := by
  filter_upwards [h] with i hi
  calc
    _ = (r i+1)^2 * (8 * (blockSize i)^3) := by ring
    _ ≤ (r i+1)^2 * (divisor i)^2 := Nat.mul_le_mul_left _ (square i)
    _ = ((r i+1)*divisor i)^2 := (mul_pow _ _ _).symm
    _ ≤ ((i+1)^5)^2 := Nat.pow_le_pow_left hi _
    _ = _ := by rw [← pow_mul]

theorem ready (h : Range r) : ∀ᶠ i in atTop, CliquePacking.Fits i ((r i+1)^2) := by
  filter_upwards [CliquePacking.ready,h] with i hi he
  exact CliquePacking.available i hi he

theorem bounded (h : Range r) : ∀ᶠ i in atTop, r i + 1 ≤ dimension i := by
  filter_upwards [CliquePacking.ready,h] with i hi he
  have ht : 0 < blockSize i := by
    unfold blockSize
    have := CliquePacking.radius_ge i hi
    omega
  have hr : (r i+1)^2 ≤ (i+1)^10 := le_trans (le_trans
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 8)) (Nat.le_mul_of_pos_right _ (by positivity))) he
  rw [Switch.Slice.Partial.Graph.Owners.Combined.Active.size_eq]
  refine le_trans ?_ (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ (0:ℕ)) (by positivity)
  rw [← pow_mul]
  exact hr

theorem decay (hr : Range r) {ε : ℕ → ℝ}
    (he : negligible (fun i ↦ ENNReal.ofReal (ε i))) :
    negligible (fun i ↦ ENNReal.ofReal ((2*((r i+1:ℕ):ℝ)) * ε i)) := by
  refine negligible_of_eventuallyLE ?_ (scaled (2*size) he)
  filter_upwards [bounded hr] with i hi
  rw [ENNReal.ofReal_mul (by positivity)]
  conv_rhs => rw [ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) (by positivity)
  rw [Polynomial.eval_mul,Polynomial.eval_ofNat,size_eq]
  exact_mod_cast Nat.mul_le_mul_left 2 hi

end

/-! ## Stored security for large sums and the unrestricted remainder -/

section
local notation "regular" => OuterLWE.Secure FreeSet.index aux

abbrev Signs (r : ℕ → ℕ) :=
  ∀ i, Fin ((r i+1)^2) → Finset (Fin (dimension i)) → Bits (dimension i)

variable {r : ℕ → ℕ}

noncomputable def tail (a : Signs r) (F : Observers) (i : ℕ) :=
  residual (r i) (profile i (a i) (scoreGap i (F i)) 0)

theorem compiled (hl : regular) (hr : Range r) (a : Signs r)
    (P : Polynomial ℕ) (F : Observers) (hf : Small F P) :
    DigitSlice.Secure noise F ↔ negligible (fun i ↦ ENNReal.ofReal (tail a F i)) := by
  obtain ⟨ε,he,hu⟩ := SparseSigns.uniform hl P
  refine ActiveSet.negligible_iff (negligible_ofReal_add
    (IntervalTriangle.zero_private hl P F hf) (decay hr he)) ?_
  filter_upwards [ready hr] with i hi
  exact comparison i hi (hu i) le_rfl (a i) (hf i)

theorem full_iff (hl : regular) (hr : Range r) (a : Signs r) : Full ↔
    ∀ (P : Polynomial ℕ) (F : Observers), Small F P →
      negligible (fun i ↦ ENNReal.ofReal (tail a F i)) :=
  ⟨fun h P F hf ↦ (compiled hl hr a P F hf).mp (h P F hf),
    fun h P F hf ↦ (compiled hl hr a P F hf).mpr (h P F hf)⟩

theorem sequence (hl : regular) (hr : Range r) (a : Signs r)
    {δ : ℕ → ℝ} (hδ : negligible (fun i ↦ ENNReal.ofReal (δ i)))
    (P : Polynomial ℕ) (F : Observers) (hf : Small F P)
    (hp : ∀ᶠ i in atTop, Near (r i) (profile i (a i) (scoreGap i (F i)) 0) (δ i)) :
    DigitSlice.Secure noise F := by
  obtain ⟨ε,he,hu⟩ := SparseSigns.uniform hl P
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add
    (IntervalTriangle.zero_private hl P F hf)
    (negligible_ofReal_add hδ (decay hr (negligible_ofReal_add hδ he))))
  filter_upwards [ready hr,hp] with i hi hh
  refine ENNReal.ofReal_le_ofReal ?_
  exact (sub_le_iff_le_add.mp ((le_abs_self _).trans (reference i (F i)))).trans
    (add_le_add le_rfl (finite i hi (hu i) le_rfl (a i) (hf i) 0 hh))

theorem approximate (hl : regular) (hr : Range r)
    {δ : ℕ → ℝ} (hδ : negligible (fun i ↦ ENNReal.ofReal (δ i)))
    (P : Polynomial ℕ) (F : Observers) (hf : Small F P)
    (hp : ∀ᶠ i in atTop, Approximates i (r i) (scoreGap i (F i)) (δ i)) :
    DigitSlice.Secure noise F := by
  let a : Signs r := fun _ _ _ _ ↦ true
  refine sequence hl hr a hδ P F hf ?_
  filter_upwards [ready hr,hp] with i hi hh
  exact near i hi le_rfl hh (a i) 0

theorem security (hl : regular) (hr : Range r)
    (P : Polynomial ℕ) (F : Observers) (hf : Small F P)
    (hp : ∀ᶠ i in atTop, Expansion i (r i) (scoreGap i (F i))) :
    DigitSlice.Secure noise F := by
  refine approximate hl hr (δ := fun _ ↦ 0) ?_ P F hf ?_
  · simp only [ENNReal.ofReal_zero]
    exact negligible_zero
  exact hp.mono fun _ hh ↦ ⟨_,hh,by simp⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.PackingDegree
