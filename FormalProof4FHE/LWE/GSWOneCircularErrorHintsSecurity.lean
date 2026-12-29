import FormalProof4FHE.LWE.GSWOneCircularErrorHintsAdaptive

/-! # Security under a growing number of adaptive error requests -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ErrorHints
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open ActiveSet (Full)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FreeSet (aux index rounds)
open IntervalTriangle (Table)

open TableParity (Tags)

open PrecisionBudget (span)
open SeedBudget (digits)

open ExactFamily (limit)

section

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
local notation "χ" i:arg => narrow (index i)
local notation "regular" => OuterLWE.Secure index aux
local notation "N" i:arg => Nat.choose (aux i) 2
local notation "Obs" i:arg => (Fin (Nat.choose (aux i) 2) → ZMod (modulus (index i))) →
  Table i → ProbComp Bool

theorem positions (i : ℕ) (h : 1 ≤ rounds i) : N i + 1 ≤ 2^(2*digits i) := by
  have hl : 0 < span i := by
    by_contra! hh
    simp [FreeSet.rounds,Nat.eq_zero_of_le_zero hh] at h
  have he := FreeSet.above i h
  have hm : aux i + 1 ≤ 256 * span i ^ 2 * rounds i ^ 2 := by
    unfold aux
    have hg : 1 ≤ span i * (rounds i)^2 := Nat.mul_pos hl (Nat.one_le_pow _ _ h)
    have hh := Nat.mul_le_mul_right ((rounds i)^2) (Nat.le_self_pow (by decide : 2 ≠ 0) (span i))
    nlinarith only [Nat.mul_le_mul_left (2*rounds i) he,hg,hh]
  have hd := hm.trans (SeedBudget.digits_bound i)
  rw [mul_comm 2 (digits i),pow_mul]
  exact le_trans (b := (aux i + 1)^2)
    (by nlinarith [Nat.choose_le_pow (aux i) 2]) (Nat.pow_le_pow_left hd _)

theorem paths (b i : ℕ) (hr : 1 ≤ rounds i) :
    (N i+1)^(limit b i) ≤ (i+1)^(2*b) := by
  have hh := Nat.div_mul_le_self (b * span i) (digits i)
  refine (Nat.pow_le_pow_left (positions i hr) _).trans ?_
  rw [← pow_mul]
  refine le_trans ?_ (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (Nat.succ_ne_zero i)) (2*b))
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  change 2 * digits i * (b * span i / digits i) ≤ span i * (2*b)
  nlinarith only [hh]

def Private (Z : Tags) (b : ℕ) := ∀ P : Polynomial ℕ,
  ∃ δ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
    ∀ᶠ i in atTop, 0 ≤ δ i ∧ ∀ F : Obs i, Adaptive (P.eval i) ∅ (limit b i) F →
      mean (χ i) (Z i) F ≤ δ i

theorem secure {Z : Tags} {b : ℕ} (hp : ExactFamily.Private Z b) : Private Z b := by
  intro P
  obtain ⟨δ,hd,ht⟩ := hp (FirstMask.budget P)
  refine ⟨_,scaled ((Polynomial.X+1)^(2*b)) hd,?_⟩
  filter_upwards [ht,FreeSet.ready] with i hi hr
  refine ⟨mul_nonneg (Nat.cast_nonneg _) hi.1,fun F hf ↦ ?_⟩
  refine (adaptive_bound (χ i) (Z i) ∅ hi.1 hf ?_).trans ?_
  · exact fun T h ↦ TaggedExact.smaller _ _ _ (CleanSample.budget_bound i P)
      (hi.2 T (by simpa using h))
  apply mul_le_mul_of_nonneg_right _ hi.1
  rw [Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one]
  exact_mod_cast paths b i hr.2.1

theorem ordinary (hl : regular) (b : ℕ) : Private 0 b :=
  secure (ExactFamily.ordinary hl b)

theorem forget {Z : Tags} {b : ℕ} (hp : Private Z b) : TableParity.Private Z := by
  apply TableMoment.forget
  intro P F hf
  obtain ⟨δ,hd,ht⟩ := hp P
  refine negligible_of_eventuallyLE ?_ hd
  filter_upwards [ht] with i hi
  apply ENNReal.ofReal_le_ofReal
  have hh := hi.2 (fun _ ↦ F i) (.stop (fun _ _ _ ↦ rfl) (fun _ ↦ hf i))
  simpa only [TableMoment.mean,TableParity.fixed_score,mean,actual,random,expectation_const] using hh

theorem triangle_iff (b : ℕ) :
    IntervalTriangle.Private ↔ Private IntervalOrdinary.correction b :=
  ⟨fun hp ↦ secure ((ExactFamily.triangle_iff b).mp hp),forget⟩

theorem full (hl : regular) {b : ℕ} (hs : Private IntervalOrdinary.correction b) : Full :=
  IntervalTriangle.sufficient hl (forget hs)

end

end FormalProof4FHE.LWE.GSWOneCircular.ErrorHints
