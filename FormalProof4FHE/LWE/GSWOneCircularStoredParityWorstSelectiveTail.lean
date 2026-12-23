import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveIncident
import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveResidual

/-! # Bounding recovery on transcripts with concentrated correct answers -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective

open GSWSelfKey Prediction BoundedMoment
section Counting

variable {X S T : Type} [Fintype X] [Nonempty S] [Fintype T]
    (μ : ProbComp X) (obs : X → T) (secret : X → S) (ok : X → Prop)

noncomputable def weightAt (t : T) :=
  expectation μ fun x ↦ if obs x = t ∧ ok x then (1:ℝ) else 0

theorem weights_sum [DecidablePred ok] :
    ∑ t, weightAt μ obs ok t = expectation μ (fun x ↦ if ok x then (1:ℝ) else 0) := by
  unfold weightAt expectation
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.mul_sum]
  by_cases h : ok x <;> simp [h]

def dispersed (h : ℕ) (t : T) : Prop :=
  ∀ s, (2:ℝ)^h * weightAt μ obs (fun x ↦ ok x ∧ secret x = s) t < weightAt μ obs ok t

noncomputable def tailMass (h : ℕ) :=
  ∑ t, if dispersed μ obs secret ok h t then weightAt μ obs ok t else 0

theorem tail_bounds [DecidableEq S] [DecidablePred ok] (h : ℕ) (δ : ℝ)
    (hp : ∀ p : T → S, expectation μ (fun x ↦ if p (obs x) = secret x then (1:ℝ) else 0) ≤ δ) :
    tailMass μ obs secret ok h ≤ expectation μ (fun x ↦ if ok x then (1:ℝ) else 0) ∧
    expectation μ (fun x ↦ if ok x then (1:ℝ) else 0) ≤ tailMass μ obs secret ok h + 2^h * δ := by
  have ex (t : T) : ∃ s, ¬dispersed μ obs secret ok h t →
      weightAt μ obs ok t ≤ 2^h * weightAt μ obs (fun x ↦ ok x ∧ secret x = s) t := by
    by_cases ht : dispersed μ obs secret ok h t
    · exact ⟨Classical.arbitrary S,fun hn ↦ (hn ht).elim⟩
    unfold dispersed at ht
    push Not at ht
    obtain ⟨s,hs⟩ := ht
    exact ⟨s,fun _ ↦ hs⟩
  choose p hq using ex
  have hn (E : X → Prop) (t : T) : 0 ≤ weightAt μ obs E t := by
    unfold weightAt
    conv_lhs => rw [← expectation_const μ (0:ℝ)]
    apply Span.mono_E
    intro x
    split <;> norm_num
  rw [← weights_sum μ obs ok]
  unfold tailMass
  constructor
  · refine Finset.sum_le_sum fun t _ ↦ ?_
    split
    · exact le_rfl
    exact hn _ _
  have hb := hp p
  rw [← weights_sum μ obs (fun x ↦ p (obs x) = secret x)] at hb
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left hb (by positivity)))
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  split
  · exact le_add_of_nonneg_right (mul_nonneg (by positivity) (hn _ _))
  next ht =>
    rw [zero_add]
    refine (hq t ht).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    apply Span.mono_E
    intro x
    by_cases he : obs x = t
    · simp only [he,true_and]
      split_ifs <;> grind
    simp [he]

end Counting


open GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Triangle.FreeMask.Extract (size)
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public.Rows.Projection (raw)
open IntervalCover.Circuit.Gates.Decode (unpack)

variable (k : ℕ) (I : Fin (count k) → Bool) (f : Guess k)
    (L : Secret k → Table k)

def translatedView (x : Secret k × View k) : View k :=
  storeTranscript (native k) (n := dimension k) (p := publicSamples k)
    (raw k x.2 + (-(L x.1),-(binaryEmbed x.1 ᵥ* L x.1)))

theorem adjusted_eq :
    adjustedRate k I f L = expectation (joint k I)
      (fun x ↦ if f (translatedView k L x) = x.1 then (1:ℝ) else 0) := by
  have h : indexedGame k I (adjust k f L) =
      joint k I >>= fun x ↦ pure (decide (f (translatedView k L x) = x.1)) := by
    simp only [indexedGame,joint,Correction.Affine.Lossy.check,bind_assoc,pure_bind]
    rfl
  rw [adjustedRate,h,PartialSearch.event]
  simp only [probOutput_pure,apply_ite ENNReal.toReal,ENNReal.toReal_one,
    ENNReal.toReal_zero,true_eq_decide_iff]

variable {T : Type} [Fintype T] (read : Batch k → T) {r : ℕ} (W : T → Plan k r)

noncomputable def diffuse (h : ℕ) :=
  tailMass (joint k I) (fun x ↦ read (raw k (translatedView k L x))) Prod.fst
    (fun x ↦ f (translatedView k L x) = x.1) h

theorem diffuse_bounds (hp : partialRead k I read W)
    {U : Type} [Fintype U] (tag : Secret k → U) (P : U → Table k) (out : U → Body k)
    (ht : ∀ s j, I j = true → signal (native k) (publicSamples k) s j =
      (binaryEmbed s ᵥ* P (tag s)) j + out (tag s) j) (h : ℕ) :
    let A := slope k I tag P
    diffuse k I f A read h ≤ adjustedRate k I f A ∧
    adjustedRate k I f A ≤ diffuse k I f A read h +
      2^h * ((Fintype.card ((Fin (size k) → ZMod (modulus k)) × U) : ℝ) * limit k r) := by
  dsimp only
  rw [adjusted_eq,diffuse]
  refine tail_bounds (joint k I)
    (fun x ↦ read (raw k (translatedView k (slope k I tag P) x))) Prod.fst
    (fun x ↦ f (translatedView k (slope k I tag P) x) = x.1) h _ ?_
  intro p
  let g : Guess k := fun v ↦ p (read (raw k v))
  have hg (X : Batch k) : g (storeTranscript (native k) (n := dimension k)
      (p := publicSamples k) X) = p (read X) := by
    simp only [g,raw,readView_storeTranscript]
  have hh := piece_bound k I g read W p hp hg tag P out ht
  rw [adjusted_eq] at hh
  exact hh

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective
