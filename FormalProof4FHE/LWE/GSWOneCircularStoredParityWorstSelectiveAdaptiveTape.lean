import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveAdaptiveChoices

/-! # Averaging the fixed-leaf argument over the public compression matrix -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Adaptive
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Triangle.FreeMask.Extract (size shift binary_cost)
open FormalProof4FHE.BlockBinary
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Lossy (check noise small flood)

variable (k : ℕ)
local notation "N" => dimension k
local notation "D" => size k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "AType" => Table k
local notation "HType" => Matrix (Fin D) (Fin M) R
local notation "CType" => Matrix (Fin N) (Fin D) R
local notation "MP" => matrixMaskProblem N D M (narrow k)
local notation "Z" => matrixErrorSampler N M (narrow k)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)

open scoped Classical
open LeftoverHash
open Correction.Affine.Rigidity.Public (swap)
local notation "V" => Fin D → R
local notation "err" => ProbComp.sampleIID M (fresh k)
local notation "I" => publicOnly k
local notation "ε" => (1/2:ℝ)^k
local notation "code" => (fun (C : CType) (s : Secret k) ↦ (binaryEmbed s ᵥ* C))

variable (f : Guess k) {T : Type} [Fintype T] (read : Batch k → T) {r : ℕ} (W : T → Plan k r)
    (g : T → Secret k) (hp : partialRead k (publicOnly k) read W)
    (hg : ∀ X, f (storeTranscript (native k) (n := dimension k) (p := publicSamples k) X) = g (read X))

include hp hg in
theorem tape_at (H : HType) (C : CType) (E : AType) (e : Body k) (s : Secret k) :
    (expectation ($ᵗ AType) fun B ↦ hit k I f H C E B s e) ≤
    expectation ($ᵗ Batch k) fun X ↦
      let t := read (fill k I (C*H+E) (code C s ᵥ* H + e) X)
      if bad k (W t) s ∨ s = g t then (1:ℝ) else 0 := by
  let a := fun u ↦ e + signal (native k) (publicSamples k) u
  let b := code C s ᵥ* H + e
  let obs := read ∘ fill k I (C*H+E) b
  have hm := filled k I read W hp (C*H+E) b
  have ht := law_list_at k obs s (fun t ↦ {g t}) (tape k a) (by
    intro u t h
    rw [tape,expectation_map,leaf k obs u t h,flat_uniform])
  rw [tape,expectation_map] at ht
  refine le_trans ?_ (ht.trans ?_)
  · apply Span.mono_E
    intro B
    have he : joinBody k I ((binaryEmbed s ᵥ* C) ᵥ* H) (binaryEmbed s ᵥ* B) +
        e + signal (native k) (publicSamples k) s =
        joinBody k I b (binaryEmbed s ᵥ* B + a s) := by
      funext j
      cases hj : I j
      · simp [a,b,joinBody,hj,add_assoc]
      simp [b,joinBody,hj,public_zero k s j hj]
    simp only [hit,he,hg,obs,Function.comp_apply,fill,Finset.mem_singleton]
    split
    next h => rw [ite_eq_left h.symm]
    split <;> norm_num
  apply Span.mono_E
  intro X
  change (if exposed k obs s (fun t ↦ {g t}) (obs X) then (1:ℝ) else 0) ≤
    if bad k (W (obs X)) s ∨ s = g (obs X) then (1:ℝ) else 0
  split
  next h =>
    have hd : bad k (W (obs X)) s ∨ s = g (obs X) := by
      rcases h with h|h
      · exact Or.inl (not_not.mp fun hn ↦ h (measured_free k obs W hm s _ hn))
      exact Or.inr (Finset.mem_singleton.mp h)
    rw [ite_eq_left hd]
  split <;> norm_num

include hp hg in
theorem fixed (hr : r+k ≤ N) (hm : Menu k W) (H : HType) (E : AType) (e : Body k) :
    (expectation ($ᵗ CType) fun C ↦ expectation ($ᵗ Secret k) fun s ↦
      expectation ($ᵗ AType) fun B ↦ hit k I f H C E B s e) ≤ fee k := by
  let t := fun X (C : CType) (y : V) ↦ read (fill k I (C*H+E) (y ᵥ* H + e) X)
  let test := fun C s X ↦ if bad k (W (t X C (code C s))) s ∨
      s = g (t X C (code C s)) then (1:ℝ) else 0
  refine le_trans (b := expectation ($ᵗ CType) fun C ↦ expectation ($ᵗ Secret k) fun s ↦
    expectation ($ᵗ Batch k) (test C s)) ?_ ?_
  · exact Span.mono_E _ fun C ↦ Span.mono_E _ (tape_at k f read W g hp hg H C E e)
  simp_rw [swap ($ᵗ Secret k) ($ᵗ Batch k)]
  rw [swap ($ᵗ CType) ($ᵗ Batch k)]
  conv_rhs => rw [← expectation_const ($ᵗ Batch k) (fee k)]
  exact Span.mono_E _ fun X ↦ choices k W (t X) g hr hm

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Adaptive
