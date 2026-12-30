import FormalProof4FHE.LWE.GSWOneCircularRelativeHintRecord

/-! # Two regimes for predicting one hint from the same relative record -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.RelativeHint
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
open FreeSet (aux index)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open SingleHint (Tests Admissible)

open HintCompletions (Codes Records Recovers)

/-! ## A logarithmic block versus a block carrying the ordinary LWE assumption -/

section

variable {u j : ℕ → ℕ} {Y : Records}

theorem short (a : ℕ) (h : ∀ᶠ i in atTop, u i ≤ PrecisionBudget.span i * a) :
    ∃ Q : Polynomial ℕ, ∀ i, 2^u i ≤ Q.eval i := by
  obtain ⟨m,hm⟩ := eventually_atTop.1 h
  let B := ∑ i ∈ Finset.range m, 2^u i
  refine ⟨(Polynomial.X + 1)^a + Polynomial.C B, fun i ↦ ?_⟩
  simp only [Polynomial.eval_add,Polynomial.eval_pow,Polynomial.eval_one,
    Polynomial.eval_X,Polynomial.eval_C]
  by_cases hi : m ≤ i
  · refine (Nat.pow_le_pow_right (by decide : 0 < 2) (hm i hi)).trans ?_
    rw [pow_mul]
    exact le_add_right (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (Nat.succ_ne_zero i)) a)
  exact le_add_left (Finset.single_le_sum (f := fun t ↦ (2:ℕ)^u t)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega : i < m)))

theorem regular (hm : Model u j Y)
    (D : Tests) (hs : HintCompletions.FitsRecord j Y D) :
    HintSlices.Covered u j D := by
  apply HintRecords.covers
  refine ⟨1,?_⟩
  filter_upwards [hm,hs] with i hi he
  intro hj
  obtain ⟨_,v,e,a,hx⟩ := hi
  refine ⟨v,e,a,?_⟩
  rw [Polynomial.eval_one]
  exact HintRecords.span i e (constant i e (by rw [← hx]; exact he hj))

theorem near (hl : OuterLWE.Secure index u) (hm : Model u j Y) (P : Polynomial ℕ)
    (D : Tests) (hd : Admissible P D) (hs : HintCompletions.FitsRecord j Y D) :
    negligible (fun i ↦ ENNReal.ofReal |HiddenHint.probability i (j i) (D i) - 1/2|) :=
  HintSlices.near hl P D hd (regular hm D hs)

theorem secure (hl : OuterLWE.Secure index u) (hm : Model u j Y) :
    HintCompletions.Private j Y :=
  fun P D hd hs ↦ HintSlices.fallible hl P D hd (regular hm D hs)

theorem full_iff (hl : OuterLWE.Secure index aux) (hm : Model u j Y)
    (a : ℕ) (h : ∀ᶠ i in atTop, u i ≤ PrecisionBudget.span i * a) :
    ∃ L : Codes (fun i ↦ 2^u i), Recovers j Y L ∧
      (Full ↔ ∀ (P : Polynomial ℕ) (F : Observers), Small F P → HintCompletions.Compiled j Y L F) := by
  obtain ⟨L,hL⟩ := recovery hm
  obtain ⟨Q,hq⟩ := short a h
  exact ⟨L,hL,HintCompletions.full_iff j Y L hl Q hq hL⟩

theorem family (hl : OuterLWE.Secure index aux) (hm : Model u j Y)
    (a : ℕ) (h : ∀ᶠ i in atTop, u i ≤ PrecisionBudget.span i * a)
    (hp : HintCompletions.Private j Y) : Operational.Reusable noise ∧ Full := by
  obtain ⟨L,hL⟩ := recovery hm
  obtain ⟨Q,hq⟩ := short a h
  exact HintCompletions.family j Y L hl Q hq hL hp

end

end FormalProof4FHE.LWE.GSWOneCircular.RelativeHint
