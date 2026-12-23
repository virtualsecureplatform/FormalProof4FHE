import FormalProof4FHE.LWE.GSWOneCircularReorderMenu

/-! # Affine phases inside the original restricted GSW game -/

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

def exterior (b : Bits (n-d)) (B : Masks q (n-d) M) : Raw :=
  Restriction.extend e g p b B 0

theorem exterior_eq (b : Bits (n-d)) (B : Masks q (n-d) M) (x : Half) :
    pad e x + exterior g p e b B = Restriction.extend e g p b B x := by
  unfold exterior Restriction.extend
  apply Prod.ext
  · change (pad e x).1 + (masks e (0,B) - _) = _
    rw [← add_sub_assoc]
    exact congrArg (fun w ↦ w - Restriction.shift e g p b) (congrArg Prod.fst (pad_add e x B 0).symm)
  · change x.2 + (0 + _ - _) = _
    rw [zero_add,add_sub_assoc]

def phase (t : Half) (s : Bits d) : Body := t.2 - vecMul (binaryEmbed s) t.1

variable (χ : ProbComp (ZMod q))

theorem normalize (a : Raw) (t : Half) (s : Bits d) :
    sensitivity g p D e χ a t s = sensitivity g p D e χ a (0,phase g p t s) s := by
  unfold sensitivity score
  apply congrArg (fun z ↦ ENNReal.toReal z - _)
  apply probOutput_congr rfl
  simp only [Twin.fixed, bind_assoc, pure_bind]
  let E := Equiv.addRight t.1
  conv_rhs => rw [← evalDist_bind_bijective_uniform_cross E E.bijective]
  refine evalDist_bind_congr' _ fun A ↦ ?_
  refine evalDist_bind_congr' _ fun f ↦ ?_
  simp only [onHalf, shifted, ← add_assoc, ← pad_sum]
  have h : ((A,vecMul (binaryEmbed s) A + f) : Half) + t =
      (E A,vecMul (binaryEmbed s) (E A) + f) + (0,phase g p t s) := by
    apply Prod.ext
    · exact (add_zero (A + t.1)).symm
    · change vecMul _ A + f + t.2 = vecMul _ (A+t.1) + f + (t.2 - vecMul _ t.1)
      rw [vecMul_add]
      abel
  rw [h]

noncomputable def accept (F : Bits d → Body) :=
  Pr[= true | Restriction.game e g p χ D F].toReal

theorem disintegrate (F : Bits d → Body) :
    accept g p D e χ F =
      𝔼 s, 𝔼 b, 𝔼 B, score (Twin.fixed χ M s)
        (onHalf g p D e (pad e (0,F s) + exterior g p e b B)) := by
  have h : evalDist (Restriction.game e g p χ D F) =
      evalDist (do
        let s ← $ᵗ Bits d
        let b ← $ᵗ Bits (n-d)
        let B ← $ᵗ Masks q (n-d) M
        Twin.fixed χ M s >>= onHalf g p D e (pad e (0,F s) + exterior g p e b B)) := by
    simp only [Restriction.game,Restriction.reduce,Twin.fixed,bind_assoc,pure_bind]
    refine evalDist_bind_congr' _ fun s ↦ ?_
    rw [rotate]
    refine evalDist_bind_congr' _ fun b ↦ ?_
    rw [rotate]
    refine evalDist_bind_congr' _ fun B ↦ ?_
    refine evalDist_bind_congr' _ fun A ↦ ?_
    refine evalDist_bind_congr' _ fun f ↦ ?_
    simp only [onHalf, shifted, ← add_assoc, ← pad_sum]
    rw [exterior_eq]
    rw [show ((A,vecMul (binaryEmbed s) A + f) : Half) + (0,F s) =
        (A,vecMul (binaryEmbed s) A + F s + f) by
          apply Prod.ext
          · exact add_zero _
          · exact add_right_comm _ _ _]
  unfold accept score
  rw [probOutput_congr rfl h]
  simp only [BlockBinary.probOutput_bind_uniform_fintype_toReal,Fintype.expect_eq_sum_div_card]

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
