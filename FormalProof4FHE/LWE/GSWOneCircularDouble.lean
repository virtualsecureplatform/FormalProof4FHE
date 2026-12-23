import FormalProof4FHE.LWE.GSWOneCircularHighSuffix

/-! # Doubling a uniform residue and adding a fair bit preserves uniformity -/

open OracleComp
open scoped FormalProof4FHE

namespace FormalProof4FHE.LWE.GSWOneCircular.High

variable {q : ℕ} [NeZero q]

def bit (b : Bool) : ZMod q := if b then 1 else 0

def double (x : ZMod q × Bool) : ZMod q := 2*x.1 + bit x.2

def carry (r : ZMod q) : Equiv.Perm (ZMod q × Bool) where
  toFun x := (x.1 + r + bit x.2, !x.2)
  invFun x := (x.1 - bit (!x.2) - r, !x.2)
  left_inv x := by simp
  right_inv x := by simp

theorem translate (u : ZMod q) :
    ∃ E : Equiv.Perm (ZMod q × Bool), ∀ x, double (E x) = double x + u := by
  have he : (2 : ZMod q) * ↑(u.val/2) + ↑(u.val%2) = u := by
    rw [← Nat.cast_ofNat (R := ZMod q) (n := 2), ← Nat.cast_mul, ← Nat.cast_add,
      Nat.div_add_mod, ZMod.natCast_zmod_val]
  rcases Nat.mod_two_eq_zero_or_one u.val with h|h
  · refine ⟨Equiv.prodCongr (Equiv.addRight (↑(u.val/2))) (Equiv.refl Bool), ?_⟩
    intro x
    change 2*(x.1 + (↑(u.val/2) : ZMod q)) + bit x.2 = 2*x.1 + bit x.2 + u
    rw [h, Nat.cast_zero, add_zero] at he
    linear_combination he
  · refine ⟨carry (↑(u.val/2)), ?_⟩
    rintro ⟨z,b⟩
    rw [h, Nat.cast_one] at he
    cases b <;> simp [double, carry, bit] <;> linear_combination he

theorem double_law (K : ZMod q → ProbComp Bool) :
    evalDist (do
      let b ← $ᵗ Bool
      let z ← $ᵗ ZMod q
      K (2*z + bit b)) = evalDist (($ᵗ ZMod q) >>= K) := by
  rw [evalDist_bind_bind_swap]
  trans evalDist (($ᵗ (ZMod q × Bool)) >>= fun x ↦ K (double x))
  · exact Restriction.split_draw (Equiv.refl (ZMod q × Bool)) (fun x ↦ K (double x))
  trans evalDist (do
    let u ← $ᵗ ZMod q
    let x ← $ᵗ (ZMod q × Bool)
    K (double x + u))
  · conv_lhs => rw [← SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero
      ($ᵗ ZMod q) (by simp)]
    refine evalDist_bind_congr' _ fun u ↦ ?_
    obtain ⟨E,hE⟩ := translate u
    conv_lhs => rw [← evalDist_bind_bijective_uniform_cross E E.bijective]
    simp only [hE]
  rw [evalDist_bind_bind_swap]
  conv_rhs => rw [← SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero
    ($ᵗ (ZMod q × Bool)) (by simp)]
  refine evalDist_bind_congr' _ fun x ↦ ?_
  let E := Equiv.addLeft (double x)
  exact evalDist_bind_bijective_uniform_cross E E.bijective K

end FormalProof4FHE.LWE.GSWOneCircular.High
