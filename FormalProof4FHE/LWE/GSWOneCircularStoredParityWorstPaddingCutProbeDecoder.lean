import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutProbeNear

/-! # Extracting each secret bit with nonadaptive membership queries -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate

variable (k : ℕ)

variable {n m d : ℕ}



open Disclosure.Selective.Counts (radixSize)
open TFHE.NoiseBounds
local notation "T" => ZMod (radixSize k * radixSize k)
local notation "NoiseT" => Edge k → T
local notation "N" => dimension k
local notation "E₀" => Fintype.card (Edge k)



noncomputable def probeDecoder (F : System k → Bool) (l : ℕ) (X : System k) : Secret k :=
  fun i ↦ decide (∃ a : Fin l, F (addRows k (probeOffset k i (a.val+1)) X) = true)

noncomputable def columnProbeCost (J L : Polynomial ℕ) := L * (injectCost + J + 1)

theorem column_probe_gates (hk : 1 ≤ k) (F : System k → Bool) (J L : Polynomial ℕ)
    (hf : Builds (systemWires k) {F} (J.eval k)) (i : Fin N) :
    Builds (systemWires k) {fun X ↦ probeDecoder k F (L.eval k) X i} ((columnProbeCost J L).eval k) := by
  let P := fun (a : Fin (L.eval k)) X ↦ F (addRows k (probeOffset k i (a.val+1)) X) = true
  have h (a : Fin (L.eval k)) :
      Builds (systemWires k) {fun X ↦ decide (P a X)} (injectCost.eval k + J.eval k) := by
    let z := probeOffset k i (a.val+1)
    simpa [pull,P,z,Function.comp_def] using! (add_rows_gates k hk z).series (hf.subst (addRows k z))
  have ht := table_or P h
  rw [Fintype.card_fin] at ht
  simp only [columnProbeCost,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one]
  refine ht.series (n := 0) (.wires (Set.singleton_subset_iff.mpr ?_))
  apply Set.mem_singleton_iff.mpr
  funext X
  apply Bool.eq_iff_iff.mpr
  simp only [probeDecoder,decide_eq_true_eq,P]

theorem probe_decode (hk : 3 ≤ k) (b l : ℕ) (hb : 2*b < radixSize k) (hl : l < radixSize k)
    (F : System k → Bool) (hf : soundTest k F b)
    (A : Coefficients k) (ha : distinctMasks k b A)
    (s : Secret k) (e : NoiseT)
    (he : ∀ j, (LatticeCrypto.centeredRepr (e j)).natAbs ≤ b)
    (h : ∀ i, s i = true → ∃ a : Fin l,
      F (equations k (A + (a.val+1) • probeColumn k i) s e) = true) :
    probeDecoder k F l (equations k A s e) = s := by
  funext i
  apply Bool.eq_iff_iff.mpr
  rw [probeDecoder,decide_eq_true_eq]
  constructor
  · rintro ⟨a,hx⟩
    obtain ⟨t,ht⟩ := hf _ hx
    have hs : s = t := by
      by_contra hn
      exact ha s t hn (probe_near k (by omega) A s t e b he i _ ht)
    subst t
    cases hi' : s i
    · exact (probe_false k hk i (a.val+1) (by omega) (by omega) b hb A s e he hi' ht).elim
    rfl
  intro hi'
  obtain ⟨a,ha'⟩ := h i hi'
  exact ⟨a,by rwa [probe_true k i _ A s e hi']⟩

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
