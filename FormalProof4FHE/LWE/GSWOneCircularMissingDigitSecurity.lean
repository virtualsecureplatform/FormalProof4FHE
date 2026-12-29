import FormalProof4FHE.LWE.GSWOneCircularMissingDigitGuess

/-! # Weak prediction of one response digit and security of the complete stored view -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.MissingDigit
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
open FreeSet (aux)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open IntervalOrdinary (Readers Efficient)
open TriangleWeak (Weak)

open ResponseFlip (changed)

/-! ## Ordinary one-sided prediction error and the two possible orientations -/

section

variable (k : ℕ)
local notation "b" => width (FreeSet.index k) - width (FreeSet.index k)/3
local notation "Tr" => IntervalTriangle.Table k
local notation "Test" => IntervalTriangle.Table k → ProbComp Bool

theorem complement (D : Test) :
    success k (FirstStable.no D) = 1 - success k D := by
  have hh (X : Tr) : correct k (FirstStable.no D) X = 1 - correct k D X := by
    unfold correct
    cases bit k X
    · rw [IntervalCover.Circuit.Gates.Decode.complement,
        IntervalCover.Circuit.Gates.Decode.complement,FirstStable.complement]
    exact FirstStable.complement _ _
  unfold success
  rw [show correct k (FirstStable.no D) = fun X ↦ 1 - correct k D X from funext hh,
    SquaredBias.expectation_sub,expectation_const]

end

theorem weak_iff (p : ℕ → ℝ) :
    Weak (fun i ↦ |2*p i-1|) ↔ Weak p ∧ Weak (fun i ↦ 1-p i) := by
  constructor
  · rintro ⟨a,ha⟩
    constructor
    · refine ⟨a+1,?_⟩
      filter_upwards [ha,eventually_ge_atTop 2] with i hi hk
      have hx : (2:ℝ) ≤ i := by exact_mod_cast hk
      have hu : 1 ≤ (i:ℝ)^a*(2*(1-p i)) :=
        hi.trans (mul_le_mul_of_nonneg_left (by linarith [le_abs_self (2*p i-1)]) (by positivity))
      rw [pow_succ',mul_assoc]
      rw [mul_left_comm] at hu
      nlinarith only [hu,mul_le_mul_of_nonneg_right hx
        (show 0 ≤ (i:ℝ)^a*(1-p i) by linarith)]
    · refine ⟨a+1,?_⟩
      filter_upwards [ha,eventually_ge_atTop 2] with i hi hk
      have hx : (2:ℝ) ≤ i := by exact_mod_cast hk
      have hu : 1 ≤ (i:ℝ)^a*(2*p i) :=
        hi.trans (mul_le_mul_of_nonneg_left (by linarith [neg_le_abs (2*p i-1)]) (by positivity))
      rw [pow_succ',mul_assoc,sub_sub_cancel]
      rw [mul_left_comm] at hu
      nlinarith only [hu,mul_le_mul_of_nonneg_right hx (show 0 ≤ (i:ℝ)^a*p i by linarith)]
  rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
  refine ⟨a+b,?_⟩
  filter_upwards [ha,hb,eventually_ge_atTop 1] with i hx hy hk
  have hh : (1:ℝ) ≤ i := by exact_mod_cast hk
  have hu : 1 ≤ (i:ℝ)^b := one_le_pow₀ hh
  have hv : 1 ≤ (i:ℝ)^a := one_le_pow₀ hh
  rw [pow_add]
  rcases le_total 0 (2*p i-1) with he|he
  · rw [abs_of_nonneg he]
    nlinarith only [one_le_mul_of_one_le_of_one_le hu hx]
  rw [abs_of_nonpos he]
  nlinarith only [one_le_mul_of_one_le_of_one_le hv hy]

/-! ## Unrestricted stored observers via one erased public digit -/

section

def predict (r : ℕ) (F : Observers) : Readers := fun i ↦ ask i (SumVotes.votes i r (F i))

def opposite (D : Readers) : Readers := fun i ↦ FirstStable.no (D i)

def Fallible (D : Readers) := Weak (fun i ↦ success i (D i))

def Private := ∀ (P : Polynomial ℕ) (D : Readers), Efficient P D → Fallible D

def Compiled (F : Observers) :=
  ∀ r, Fallible (predict r F) ∧ Fallible (opposite (predict r F))

theorem congr {f g : ℕ → ℝ} (h : ∀ᶠ i in atTop, f i = g i) : Weak f ↔ Weak g := by
  constructor <;> rintro ⟨a,ha⟩ <;> refine ⟨a,?_⟩
  · filter_upwards [ha,h] with i hi hx using hx ▸ hi
  filter_upwards [ha,h] with i hi hx using hx.symm ▸ hi

theorem voters (F : Observers) :
    SumVotes.Compiled changed F ↔ Compiled F := by
  apply forall_congr'
  intro r
  unfold Fallible opposite
  simp only [complement]
  rw [← weak_iff]
  apply congr
  filter_upwards [WideCenter.plenty,FreeSet.growing.eventually (eventually_ge_atTop 1)]
    with i hp hr
  exact (identity i (ResponseFlip.exists_column i hr) (ResponseFlip.within i hp)
    (SumVotes.votes i r (F i))).symm

theorem polynomial (P : Polynomial ℕ) (F : Observers) (hf : Small F P) (r : ℕ) :
    Efficient (FirstMask.budget (SumVotes.budget r P)) (predict r F) :=
  fun i ↦ efficient i _ _ (SumVotes.efficient i r P _ (hf i)).1

theorem invert {P : Polynomial ℕ} {D : Readers} (h : Efficient P D) :
    Efficient (P+1) (opposite D) := by
  intro i
  rw [Polynomial.eval_add,Polynomial.eval_one]
  exact FirstStable.flip (h i)
local notation "regular" => OuterLWE.Secure FreeSet.index aux

theorem compiled (hl : regular) (P : Polynomial ℕ) (F : Observers) (hf : Small F P) :
    DigitSlice.Secure noise F ↔ Compiled F :=
  (SumVotes.compiled hl ResponseFlip.first_covered P F hf).trans (voters F)

theorem full_iff (hl : regular) :
    Full ↔ ∀ (P : Polynomial ℕ) (F : Observers), Small F P → Compiled F :=
  ⟨fun h P F hf ↦ (compiled hl P F hf).mp (h P F hf),
    fun h P F hf ↦ (compiled hl P F hf).mpr (h P F hf)⟩

theorem family (hl : regular) (ha : Private) : Operational.Reusable noise ∧ Full := by
  refine ⟨Operational.interval_correct,(full_iff hl).mpr fun P F hf r ↦ ?_⟩
  have hp := polynomial P F hf r
  exact ⟨ha _ _ hp,ha _ _ (invert hp)⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.MissingDigit
