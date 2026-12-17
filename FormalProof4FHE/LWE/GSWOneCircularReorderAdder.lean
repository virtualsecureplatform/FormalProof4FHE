import FormalProof4FHE.LWE.GSWOneCircularReorderCircuit

/-! # Adding a fixed residue modulo a power of two with Boolean gates -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit

variable {X : Type} {w q : ℕ} {S : Signals X}

def word (w : ℕ) (x : ZMod q) := BitVec.ofNat w x.val

theorem word_add (hq : q = 2^w) (x z : ZMod q) :
    word w (x + z) = word w x + word w z := by
  subst q
  unfold word
  rw [ZMod.val_add,← BitVec.ofNat_add]
  apply BitVec.eq_of_toNat_eq
  simp

theorem carry (f : X → BitVec w) (z : BitVec w)
    (h : ∀ i < w, Builds S {fun x ↦ (f x).getLsbD i} 0) (i : ℕ) (hi : i ≤ w) :
    Builds S {fun x ↦ BitVec.carry i (f x) z false} i := by
  induction i with
  | zero =>
    simp only [BitVec.carry_zero]
    exact .constant _ _
  | succ i ih =>
    simp only [BitVec.carry_succ]
    simpa only [zero_add] using combine (h i hi) (ih (by omega))
      (fun a b ↦ Bool.atLeastTwo a (z.getLsbD i) b)

theorem add (hq : q = 2^w) (f : X → ZMod q) (z : ZMod q)
    (h : ∀ i < w, Builds S {fun x ↦ (word w (f x)).getLsbD i} 0) (i : Fin w) :
    Builds S {fun x ↦ (word w (f x + z)).getLsbD i.val} w := by
  simp only [word_add hq,BitVec.getLsbD_add i.isLt]
  exact .budget (combine (h i i.isLt)
    (carry (fun x ↦ word w (f x)) (word w z) h i i.isLt.le)
    (fun a b ↦ a ^^ ((word w z).getLsbD i ^^ b))) (by omega)

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
