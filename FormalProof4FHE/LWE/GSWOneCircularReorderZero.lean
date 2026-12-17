import FormalProof4FHE.LWE.GSWOneCircularReorderAffine

/-! # The zero key as a fixed translation for each exterior secret -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Extrapolate BinaryGuessCheck
open Matrix Recycle Restriction GSWSelfKey GSWSampling Prediction GSWStoredSecurityView
  GSWMixedStoredView GSWQuadraticPreimage Direct.Complement

variable {q n d : ℕ} [NeZero q] (g : GSWGadget.Parameters q)
  (p : ℕ) (D : Observer g n p) (e : Fin d ⊕ Fin (n-d) ≃ Fin n)
local notation "M" => errorCount g n p
local notation "Raw" => BatchTranscript (ZMod q) n M
local notation "Half" => BatchTranscript (ZMod q) d M
local notation "Body" => Fin M → ZMod q

def correction (b : Bits (n-d)) : Half :=
  let C := (masks e).symm (Restriction.shift e g p b)
  (C.1, Layout.cross g n p (known e b) - vecMul (binaryEmbed b) C.2)

theorem phase_zero (s : Bits d) (b : Bits (n-d)) :
    phase g p (correction g p e b) s = Layout.cross g n p (known e b) -
      vecMul (binaryEmbed (join e Bool (s,b))) (Restriction.shift e g p b) := by
  let C := (masks e).symm (Restriction.shift e g p b)
  have h := joined e s b C.1 C.2
  rw [Prod.mk.eta,show masks e C = _ from (masks e).apply_symm_apply _] at h
  rw [h]
  change _ - vecMul _ C.2 - vecMul _ C.1 = _
  abel

variable (χ : ProbComp (ZMod q))

theorem zero_average :
    Pr[= true | zero g n p χ >>= D].toReal =
      𝔼 s, 𝔼 b, 𝔼 B, score (Twin.fixed χ M s)
        (onHalf g p D e (pad e (0,phase g p (correction g p e b) s) + exterior g p e b B)) := by
  have hu : evalDist (zero g n p χ >>= D) = evalDist (do
      let s ← $ᵗ Bits n
      Twin.fixed χ M s >>= liftObserver g n p D) := by
    simp [zero, LearningWithErrors.distr, binary, embeddedBatchProblem, Twin.fixed, liftObserver,
      monad_norm]
    rw [evalDist_bind_bind_swap]
  have h : evalDist (zero g n p χ >>= D) =
      evalDist (do
        let s ← $ᵗ Bits d
        let b ← $ᵗ Bits (n-d)
        let B ← $ᵗ Masks q (n-d) M
        Twin.fixed χ M s >>= onHalf g p D e
          (pad e (0,phase g p (correction g p e b) s) + exterior g p e b B)) := by
    rw [hu]
    simp only [Twin.fixed,bind_assoc,pure_bind]
    conv_lhs => rw [← split_draw (join e Bool)]
    refine evalDist_bind_congr' _ fun s ↦ ?_
    refine evalDist_bind_congr' _ fun b ↦ ?_
    let E := (masks (q := q) (m := M) e).trans (Equiv.subRight (Restriction.shift e g p b))
    conv_lhs => rw [← split_draw E, evalDist_bind_bind_swap]
    refine evalDist_bind_congr' _ fun B ↦ ?_
    refine evalDist_bind_congr' _ fun A ↦ ?_
    refine evalDist_bind_congr' _ fun f ↦ ?_
    simp only [onHalf, shifted, ← add_assoc, ← pad_sum]
    rw [exterior_eq,phase_zero]
    simp only [Restriction.extend, Prod.fst_add, Prod.snd_add, add_zero,
      E,Equiv.trans_apply,Equiv.subRight_apply,vecMul_sub,joined]
    congr 3
    abel
  unfold score
  rw [probOutput_congr rfl h]
  simp only [BlockBinary.probOutput_bind_uniform_fintype_toReal,Fintype.expect_eq_sum_div_card]

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
