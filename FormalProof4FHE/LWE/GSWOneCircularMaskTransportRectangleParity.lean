import FormalProof4FHE.LWE.GSWOneCircularMaskTransportRectangleTripleFamily

/-! # Resampling pairs while keeping their parity fixed -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.Rectangle.Grid.Paired
open Restriction Interaction GSWSelfKey GSWSampling Prediction Parity Extrapolate Tangent

variable {q l d n m : ℕ} [NeZero q] (e : Fin l ⊕ Fin l ≃ Fin n)
local notation "Batch" => BatchTranscript (ZMod q) n m
local notation "ones" => (fun _ : Fin l ↦ true)

def joinKey := keys e ones ones

variable (χ : ProbComp (ZMod q)) (K : Bits n → BatchTranscript (ZMod q) n m → ProbComp Bool)

def extend (a : Bits l) (X : BatchTranscript (ZMod q) l m) : ProbComp Bool := do
  let b ← $ᵗ Bits l
  let B ← $ᵗ Masks q l m
  K (joinKey e (a,b))
    (maskPerm e ones ones b (X.1,B), X.2 + vecMul (binaryEmbed b) B)

theorem real :
    evalDist (Pair.instanceDraw l m χ >>= fun x ↦ extend e K x.1 x.2) =
      evalDist (Pair.instanceDraw n m χ >>= fun x ↦ K x.1 x.2) := by
  simp only [Pair.instanceDraw, extend, bind_assoc, pure_bind]
  conv_rhs => rw [← split_draw (joinKey e)]
  refine evalDist_bind_congr' _ fun a ↦ ?_
  rw [rotate]
  refine evalDist_bind_congr' _ fun b ↦ ?_
  conv_rhs => rw [← split_draw (maskPerm e ones ones b)]
  refine evalDist_bind_congr' _ fun A ↦ ?_
  rw [evalDist_bind_bind_swap]
  refine evalDist_bind_congr' _ fun B ↦ ?_
  refine evalDist_bind_congr' _ fun f ↦ ?_
  rw [joinKey, Parity.phase, add_right_comm]

theorem uniform (a : Bits l) :
    evalDist (($ᵗ BatchTranscript (ZMod q) l m) >>= extend e K a) =
      evalDist (do
        let b ← $ᵗ Bits l
        let X ← $ᵗ Batch
        K (joinKey e (a,b)) X) := by
  unfold extend
  rw [evalDist_bind_bind_swap]
  refine evalDist_bind_congr' _ fun b ↦ ?_
  conv_lhs => rw [← split_draw (Equiv.refl (BatchTranscript (ZMod q) l m))]
  conv_rhs => rw [← split_draw (Equiv.refl Batch), ← split_draw (maskPerm e ones ones b)]
  refine evalDist_bind_congr' _ fun A ↦ ?_
  rw [evalDist_bind_bind_swap]
  refine evalDist_bind_congr' _ fun B ↦ ?_
  let E := Equiv.addRight (vecMul (binaryEmbed b) B)
  exact evalDist_bind_bijective_uniform_cross E E.bijective
    (fun y ↦ K (joinKey e (a,b)) (maskPerm e ones ones b (A,B),y))


def refresh (W : Groups l) (s : Bits n) (y : Bits l) :=
  let z := (joinKey e).symm s
  joinKey e (replace W z.1 y,z.2)

theorem refreshed (W : Groups l) (a b y : Bits l) :
    refresh e W (joinKey e (a,b)) y = joinKey e (replace W a y,b) := by
  simp [refresh]

theorem unchanged (s : Bits n) (y : Bits l) : refresh e ∅ s y = s := by
  obtain ⟨⟨a,b⟩,rfl⟩ := (joinKey e).surjective s
  rw [refreshed,show replace ∅ a y = a by funext i; simp [replace]]

end FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.Rectangle.Grid.Paired
