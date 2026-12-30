import FormalProof4FHE.LWE.GSWOneCircularLevelMomentBound
import FormalProof4FHE.LWE.GSWOneCircularBodyPowerFamily

/-! # Stored security from inverse-polynomial phase accuracy -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.LevelAccuracy
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction hiding fixed
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW

open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open TFHE.NoiseBounds
open NativeTriangle (low)
open IntervalCover (noise)
open FreeSet (aux)
open ActiveSet (Full)
open DigitSlice (Observers)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open Tangent.Clique.Direct.Reorder.Block.Fixed Extrapolate
open PhaseBatch (phase)
open SeedTransform (Maps Built)
open LevelMoment (success)

/-! ## Every fixed polynomial precision fits below the recycled width -/

section

theorem room (P : Polynomial ℕ) :
    ∀ᶠ i in atTop, P.eval i ≤ 2^(width (FreeSet.index i)/3) := by
  filter_upwards [IntervalDepth.uniform_rate (scaled P IntervalTriangle.decay) 0] with i hi
  rw [pow_zero,one_mul] at hi
  have h₀ : 1/((i:ℝ)+1) ≤ 1 := by rw [div_le_iff₀ (by positivity)]; simp
  have h := ((le_max_left _ _).trans hi).trans h₀
  rw [div_pow,one_pow,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),one_mul] at h
  exact_mod_cast h

theorem width_bound (c : ℕ) :
    ∀ᶠ i in atTop, Query.depth c i ≤ width (FreeSet.index i)/3 := by
  filter_upwards [room (Query.poly c)] with i hi
  have h := (Query.depth_upper c i).trans hi
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by omega)

theorem space (c : ℕ) (P : Polynomial ℕ) :
    ∀ᶠ i in atTop, (2^Query.depth c i)*P.eval i ≤ 2^(width (FreeSet.index i)/3) := by
  filter_upwards [room (Query.poly c * P)] with i hi
  rw [Polynomial.eval_mul] at hi
  exact (Nat.mul_le_mul_right _ (le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 4))
    (Query.depth_upper c i))).trans hi

noncomputable def factor : Polynomial ℕ := 2*rowPolynomial*(IntervalBits.factor+2)

theorem loss (c : ℕ) :
    ∀ᶠ i in atTop, 2*IntervalBits.loss i (Query.depth c i) ≤
      ((factor.eval i:ℕ):ℝ)*(1/2:ℝ)^Query.depth c i := by
  filter_upwards [width_bound c,IntervalCover.eventually_ready] with i hi he
  have hw := (IntervalTriangle.widths i).2.2
  have hb := IntervalBits.loss_bound i he (h := Query.depth c i) (by omega)
  rw [factor,Polynomial.eval_mul,Polynomial.eval_mul,Polynomial.eval_ofNat,
    rowPolynomial_eval,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
  exact (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 2)).trans
    (le_of_eq (by unfold count; ring))

end

/-! ## The full comparison from a family of inverse-polynomial accuracies -/

section
local notation "regular" => OuterLWE.Secure FreeSet.index aux

/-- A different polynomial program and reciprocal success bound may be
chosen for each precision. The low phase of the program vanishes. -/
def Programs : Prop :=
  ∀ c : ℕ, ∃ (U : Maps) (C L : Polynomial ℕ), Built U C ∧
    ∀ᶠ i in atTop, 1 ≤ ((L.eval i:ℕ):ℝ) * success i (Query.depth c i) (U i)

theorem cutoff {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i)
    (h : ∀ c, ∃ u : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (u i)) ∧
      ∀ᶠ i in atTop, (f i)^2 ≤ u i + 2*IntervalBits.loss i (Query.depth c i)) :
    negligible (fun i ↦ ENNReal.ofReal (f i)) := by
  choose u hu he using h
  refine SearchFiber.decay_of_square f hf ?_
  refine BodyGrid.Power.decay (fun i ↦ f i ^ 2) (fun _ ↦ sq_nonneg _) factor
    (fun c i ↦ max (u c i) 0) (fun _ _ ↦ le_max_right _ _) ?_ ?_
  · intro c
    simpa using hu c
  intro c
  filter_upwards [he c,loss c] with i hi hh
  exact hi.trans (add_le_add (le_max_left _ _) hh)

theorem near (hl : regular) (h : Programs) (P : Polynomial ℕ)
    (F : Observers) (hf : Small F P) : TriangleWeak.Near F := by
  refine cutoff (f := fun i ↦ TriangleWeak.gap i (F i)) (fun _ ↦ abs_nonneg _) ?_
  intro c
  obtain ⟨U,C,L,hu,hs⟩ := h c
  have hm := LevelMoment.small hl (Query.depth c) hu P F hf
  refine ⟨_,negligible_ofReal_add (PackedRange.twice IntervalTriangle.small_cost)
    (scaled L hm),?_⟩
  filter_upwards [hs,width_bound c] with i hi he
  refine (LevelMoment.estimate i (Query.depth c i) he (F i) _ hi).trans ?_
  unfold VariableLevel.cost
  exact le_of_eq (by ring)

theorem family (hl : regular) (h : Programs) : Operational.Reusable noise ∧ Full := by
  refine ⟨Operational.interval_correct,fun P F hf ↦ ?_⟩
  exact (TriangleWeak.compiled hl P F hf).mpr
    ((TriangleWeak.amplified F).mp (near hl h P F hf))

theorem programs (h : ∀ c : ℕ, ∃ C L : Polynomial ℕ, ∀ᶠ i in atTop,
    ∃ U : IntervalTriangle.Table i → IntervalTriangle.Table i,
      Builds (IntervalTriangle.signals i) (pull U (IntervalTriangle.signals i)) (C.eval i) ∧
      1 ≤ ((L.eval i:ℕ):ℝ) * success i (Query.depth c i) U) : Programs := by
  intro c
  obtain ⟨C,L,hc⟩ := h c
  obtain ⟨N,hN⟩ := eventually_atTop.1 hc
  choose U hb he using hN
  refine ⟨fun i ↦ if hi : N ≤ i then U i hi else id,C,L,?_,?_⟩
  · intro i
    dsimp only
    split
    · exact hb _ (by assumption)
    refine .budget (.wires ?_) (Nat.zero_le _)
    rintro _ ⟨a,ha,rfl⟩
    exact ha
  filter_upwards [eventually_ge_atTop N] with i hi
  simpa only [dite_eq_left hi] using he i hi

end

end FormalProof4FHE.LWE.GSWOneCircular.LevelAccuracy
