module
public import FormalProof4FHE.HasteBoots.WhirConcreteV13Key

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirConcreteV13Rows
open NativeFields (Goldilocks)
open WhirConcreteV13Key
open NativeBlindRotation (mul)
noncomputable section

variable (a : Coins)
theorem rotationRows (i : Fin 728) (h : Bool) (l : Fin 8) :
    let row := (generate a).blind i h l
    let r := a.rotation i h l
    row false = r.nonce + (if h then 0 else gadget a i l) ∧
    row true = mul r.nonce (ring a) + r.noise + (if h then gadget a i l else 0) := by
  cases h <;> simp only [generate,blind,zeroRow,Bool.false_eq_true,Bool.true_eq_false,ite_true,ite_false,and_self]

theorem switchingRows (l : Fin 13) :
    let row := (generate a).switching l
    let d := a.switching l
    row false = d.nonce ∧ ∀ k, row true k - mul d.nonce (padded a) k =
      d.noise k + (2 : Goldilocks) ^ (5*l.val) * ring a k := by
  simp only [generate,switching,zeroRow,Bool.false_eq_true,ite_true,ite_false,add_zero,true_and,Pi.add_apply]
  · intro k
    exact (show ∀ x y z : Goldilocks, (x + y + z) - x = y + z by
      intro x y z; rw [add_assoc,add_comm x,add_sub_cancel_right])
      (mul (a.switching l).nonce (padded a) k) ((a.switching l).noise k)
      ((2 : Goldilocks) ^ (5*l.val) * ring a k)

end
end FormalProof4FHE.HasteBoots.WhirConcreteV13Rows
