import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstMaskInjection

/-! # A bound on stable full-view recoveries from the genuine key -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public (swap)


variable (k : ℕ) {T : Type} (read : Batch k → T)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "fixedKey" => fixedRealView (p := publicSamples k) (native k)




open Correction.Affine (cross applyShift genuine response)

variable {r : ℕ} (W : T → Plan k r) (f : Guess k)


noncomputable def kept :=
  expectation ($ᵗ Secret k) fun s ↦ expectation (fixedKey (fresh k) s)
    fun X ↦ if f (save X) = s ∧ stable k read W f s X ∧ s ∉ failures k W (read X)
      then (1:ℝ) else 0

noncomputable def changed :=
  expectation ($ᵗ Secret k) fun s ↦ expectation (fixedKey (fresh k) s)
    fun X ↦ if f (save X) = s ∧ ¬stable k read W f s X ∧ s ∉ failures k W (read X)
      then (1:ℝ) else 0

theorem split_remaining :
    remaining k read (failures k W) f = changed k read W f + kept k read W f := by
  unfold remaining changed kept
  rw [← expectation_add]
  apply congrArg (expectation _)
  funext s
  rw [← expectation_add]
  apply congrArg (expectation _)
  funext X
  by_cases h : stable k read W f s X <;> simp [h]

theorem original_eq (s : Secret k) (e : Body k) (A : Table k) :
    original k s e A =
      (A,binaryEmbed s ᵥ* A + signal (native k) (publicSamples k) s + e) := by
  let x : Sample k := (s,A,binaryEmbed s ᵥ* A + e)
  have hh : original k s e A = x.2 + actual k x := by
    rw [Correction.Affine.split_signal,← add_assoc]
    rfl
  rw [hh]
  simp only [x,actual,Prod.mk_add_mk,add_zero,add_right_comm (vecMul _ _) e]

theorem kept_le (hm : measured k read W) :
    kept k read W f ≤ expectation (source k) (fun x ↦ response k f x (genuine k)) := by
  simp only [kept,fixedRealView,GSWBinaryRandomization.realView,source,Pair.instanceDraw,
    Span.bind_E,expectation_pure]
  apply Span.mono_E
  intro s
  rw [swap,swap ($ᵗ Table k)]
  apply Span.mono_E
  intro e
  have hh := inject_masks k read W f hm s e
  simp only [original_eq] at hh
  exact hh

theorem change_bounds (hm : measured k read W) :
    changed k read W f ≤ wins k f ∧
    wins k f ≤ changed k read W f + expectation (source k) (fun x ↦ response k f x (genuine k))
      + hitRate k read (failures k W) := by
  have hh := remove_list k read (failures k W) f
  rw [split_remaining] at hh
  refine ⟨(le_add_of_nonneg_right ?_).trans hh.1,
    hh.2.trans (add_le_add (add_le_add le_rfl (kept_le k read W f hm)) le_rfl)⟩
  unfold kept
  conv_lhs => rw [← expectation_const ($ᵗ Secret k) (0:ℝ)]
  apply Span.mono_E
  intro s
  conv_lhs => rw [← expectation_const (fixedKey (fresh k) s) (0:ℝ)]
  apply Span.mono_E
  intro X
  split <;> norm_num

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure
