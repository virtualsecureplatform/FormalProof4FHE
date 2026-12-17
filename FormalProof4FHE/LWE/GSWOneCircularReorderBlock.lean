import FormalProof4FHE.LWE.GSWOneCircularReorderPath

/-! # Keeping all exterior controls in their original places -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block
open Recycle Restriction GSWSelfKey GSWSampling Prediction Interaction Extrapolate
  GSWStoredSecurityView GSWMixedStoredView Direct.Complement

variable {q n d : ℕ} [NeZero q] (χ : ProbComp (ZMod q)) (g : GSWGadget.Parameters q)
  (p : ℕ) (D : Observer g n p)
local notation "M" => errorCount g n p
local notation "Raw" => BatchTranscript (ZMod q) n (M+M)


variable (e : Fin d ⊕ Fin (n-d) ≃ Fin n)

def fill (s : Bits n) (a : Bits d) := join e Bool (a, ((join e Bool).symm s).2)

def probe (s : Bits n) :=
  letI := Internal.Shuffle.permSampler d
  Color.mix fun j : Fin (d+1) ↦ Color.mix fun π : Equiv.Perm (Fin d) ↦
    Complement.test g p D (fill e s (template j ∘ π))

noncomputable def mass (s : Bits n) :=
  𝔼 j : Fin (d+1), 𝔼 π : Equiv.Perm (Fin d),
    (effect χ g p D s (fill e s (template j ∘ π)))^2

theorem conditional (s : Bits n) :
    score (Twin.fixed χ (M+M) s) (probe g p D e s) = 1/2 + mass χ g p D e s / 16 := by
  let _ := Internal.Shuffle.permSampler d
  have h (y : Bits n) : score (Twin.fixed χ (M+M) s) (Complement.test g p D y) =
      1/2 + (effect χ g p D s y)^2 / 16 := by
    obtain ⟨T,rfl⟩ := (guessAt s).surjective y
    exact exact_score χ g p D s T
  simp only [probe, Square.mix_score,h,mass,Finset.expect_add_distrib,
    Finset.expect_const Finset.univ_nonempty]
  simp only [Fintype.expect_eq_sum_div_card,← Finset.sum_div]
  ring

theorem null (s : Bits n) : score ($ᵗ Raw) (probe g p D e s) = 1/2 := by
  let _ := Internal.Shuffle.permSampler d
  simp only [probe,Square.mix_score,Complement.test,Square.check_uniform,
    Finset.expect_const Finset.univ_nonempty]

def trial := Prefix.padWith e (probe g p D e)

theorem identity :
    delta (LearningWithErrors.distr (binary d (M+M) χ))
      (LearningWithErrors.uniformDistr (binary d (M+M) χ)) (trial g p D e) =
        (𝔼 s, mass χ g p D e s) / 16 := by
  have hr := Prefix.realWith e χ (probe g p D e) (by
    intro x y
    simp only [probe, fill, Equiv.symm_apply_apply])
  have hu := Prefix.uniformWith e χ (probe g p D e)
  have he : evalDist (Pair.instanceDraw n (M+M) χ >>= fun x ↦ probe g p D e x.1 x.2) =
      evalDist (do
        let s ← $ᵗ Bits n
        Twin.fixed χ (M+M) s >>= probe g p D e s) := by
    simp only [Pair.instanceDraw, Twin.fixed, bind_assoc, pure_bind]
  unfold LearningWithErrors.realExperiment at hr
  unfold LearningWithErrors.randomExperiment at hu
  unfold trial
  unfold delta score
  rw [probOutput_congr rfl (hr.trans he), probOutput_congr rfl hu,
    BlockBinary.probOutput_bind_uniform_fintype_toReal,
    BlockBinary.probOutput_bind_uniform_fintype_toReal]
  change (∑ s, score (Twin.fixed χ (M+M) s) (probe g p D e s)) / _ -
    (∑ b : Bits (n-d), score ($ᵗ BatchTranscript (ZMod q) n (M+M))
      (probe g p D e (join e Bool (fun _ ↦ false,b)))) / _ = _
  rw [← Fintype.expect_eq_sum_div_card, ← Fintype.expect_eq_sum_div_card]
  simp_rw [conditional, null]
  simp only [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty,
    add_sub_cancel_left,Fintype.expect_eq_sum_div_card,← Finset.sum_div]
  ring

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block
