import FormalProof4FHE.LWE.GSWOneCircularReorderTranslations

/-! # Fixing all auxiliary randomness of the flooded block test -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed
open Extrapolate BinaryGuessCheck
open Matrix Recycle Restriction GSWSelfKey GSWSampling Prediction GSWStoredSecurityView
  GSWMixedStoredView GSWQuadraticPreimage Direct.Complement

variable {q n d : ℕ} [NeZero q] (g : GSWGadget.Parameters q)
  (p : ℕ) (D : Observer g n p) (e : Fin d ⊕ Fin (n-d) ≃ Fin n)
local notation "M" => errorCount g n p
local notation "Raw" => BatchTranscript (ZMod q) n M
local notation "Wide" => BatchTranscript (ZMod q) n (M+M)
local notation "Input" => BatchTranscript (ZMod q) d (M+M)



variable (X Y : ProbComp (BatchTranscript (ZMod q) d (errorCount g n p + errorCount g n p)))

theorem bound (extra : ProbComp (ZMod q)) (b : ℝ)
    (hb : ∀ z, |delta X Y (test g p D e z)| ≤ b) :
    4 * |delta X Y (NoiseFlooding.reduction extra (trial g p D e))| ≤ b := by
  let _ := Internal.Shuffle.permSampler d
  have hm {ι : Type} [Fintype ι] (C : ProbComp ι) (K : Input → ι → ProbComp Bool)
      (h : ∀ i, 4 * |delta X Y (fun w ↦ K w i)| ≤ b) :
      4 * |delta X Y (fun w ↦ C >>= K w)| ≤ b :=
    mixture X Y C (fun i w ↦ K w i) b h
  unfold NoiseFlooding.reduction NoiseFlooding.flood
  simp only [bind_assoc,pure_bind]
  unfold trial Prefix.padWith probe Color.mix
  apply hm (ProbComp.sampleIID (M+M) extra)
  intro f
  apply hm ($ᵗ Bits (n-d))
  intro s
  apply hm ($ᵗ Masks q (n-d) (M+M))
  intro B
  apply hm ($ᵗ Fin (d+1))
  intro j
  apply hm ($ᵗ Equiv.Perm (Fin d))
  intro π
  simp only [add_assoc,pad_add]
  exact translated g p D e X Y b hb _ _

theorem select (extra : ProbComp (ZMod q)) :
    ∃ z, 4 * |delta X Y (NoiseFlooding.reduction extra (trial g p D e))| ≤
      |delta X Y (test g p D e z)| := by
  obtain ⟨z,_,hz⟩ := Finset.exists_max_image Finset.univ
    (fun z ↦ |delta X Y (test g p D e z)|) Finset.univ_nonempty
  exact ⟨z,bound g p D e X Y extra _ (fun t ↦ hz t (Finset.mem_univ _))⟩

theorem lwe (χ extra : ProbComp (ZMod q)) :
    ∃ z, 4 * LearningWithErrors.realAdvantage (binary d (M+M) χ)
        (NoiseFlooding.reduction extra (trial g p D e)) ≤
      LearningWithErrors.realAdvantage (binary d (M+M) χ) (test g p D e z) := by
  simp only [advantage_eq_boolDistAdvantage]
  exact select g p D e _ _ extra

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed
