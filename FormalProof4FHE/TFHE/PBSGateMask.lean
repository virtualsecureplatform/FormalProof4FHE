module

public import FormalProof4FHE.TFHE.PBSPrimitive
public import FormalProof4FHE.TFHE.PBSGates

@[expose] public section

/-! The low mask of a two-input TFHEpp gate. Only the prefix of the
first operand has to be uniform. The other mask may be fixed. In
particular XOR uses even high words throughout the combined TLWE. -/

namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive

open MeasureTheory ProbabilityTheory Words Projected
open scoped BigOperators Fin.CommRing

noncomputable section

namespace Gates

variable (g : Gate) (s : Setup stock) (y : Gate.Mask stock)

def leftMask (a : Prefix) : Gate.Mask stock :=
  ⟨fun i => (a i).val, s.suffixMask⟩

def combined (a : Prefix) : Setup stock :=
  Gate.withMask s (g.merge (leftMask s a) y)

def drawSetup (m : Masks) : Setup stock :=
  withRing (combined g s y (splitMasks m).1) (splitMasks m).2

/-- A unit step at level zero needs only half a high-word step for XOR. -/
def move (b : RoundIdx → Fin 32) : Equiv.Perm Prefix :=
  Equiv.piCongrRight fun i => addWord ((65536 / g.form.left) * (b i).val)

theorem step : g.form.left * (65536 / g.form.left) = 65536 := by
  cases g <;> decide +kernel

theorem component_move (x : Word) (z : ℤ) (u : Fin 32) :
    g.component (addWord ((65536 / g.form.left) * u.val) x).val z ≡
      g.component x.val z + 65536 * u.val [ZMOD 2^32] := by
  have h := ((addWord_mod ((65536 / g.form.left) * u.val) x).mul_left g.form.left).add_right
    (g.form.right*z)
  rw [mul_add, ← mul_assoc, step, add_right_comm] at h
  unfold Gate.component
  exact (Int.ModEq.trans (Int.emod_emod _ _) h).trans
    ((show (_ % (2^32:ℤ)) ≡ _ [ZMOD 2^32] from Int.emod_emod _ _).symm.add_right _)

theorem fields (a : Prefix) (b : RoundIdx → Fin 32) :
    lowField (combined g s y (move g b a)) = lowField (combined g s y a) + b := by
  funext i
  have h : ((combined g s y (move g b a)).address 0 0).mask i ≡
      ((combined g s y a).address 0 0).mask i + (b i).val [ZMOD 32] :=
    shift_mask (combined g s y a) (combined g s y a).prefixMask
      (combined g s y (move g b a)).prefixMask b i (component_move g (a i) (y.front i) (b i))
  rw [lowField, Pi.add_apply, lowField]
  apply Fin.ext
  rw [Fin.val_intCast, Fin.val_add, Fin.val_intCast]
  norm_num [Int.ModEq] at h
  omega

theorem low_uniform (f : (RoundIdx → Fin 32) → ℝ) :
    (𝔼 a, f (lowField (combined g s y a))) = 𝔼 b, f b :=
  fields_uniform (combined g s y) (move g) (fields g s y) f

theorem mean (f : Setup stock → ℝ) :
    (𝔼 m, f (drawSetup g s y m)) = 𝔼 a, 𝔼 R, f (withRing (combined g s y a) R) := by
  have h := Fintype.expect_equiv splitMasks (fun m => f (drawSetup g s y m))
    (fun u => f (withRing (combined g s y u.1) u.2)) (fun _ => rfl)
  rw [← Finset.univ_product_univ, Finset.expect_product] at h
  exact h

theorem mask_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (m : MaskSource μ) :
    μ.real {ω | maskPass (drawSetup g s y (m.draw ω)) ≠ true} ≤ 1 / 2^43 := by
  rw [m.joint.measureReal_eq (p := fun a => maskPass (drawSetup g s y a) ≠ true)
    ((Set.to_countable _).measurableSet), uniform_mean, mean g s y (fun u => flag (maskPass u ≠ true))]
  have hr (a : Prefix) (R : RingTape) :
      maskPass (withRing (combined g s y a) R) = maskPass (combined g s y a) := rfl
  simp only [hr, Fintype.expect_const]
  exact prefix_tail_of_uniform _ (low_uniform g s y)

end Gates
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive
