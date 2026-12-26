module
public import FormalProof4FHE.TFHE.PBSConeSlice
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Cone
open Double Triple.Dormant

theorem eval_logic (f : ℕ → Bool) (os : List Op) (i : ℕ) :
    eval (Gate.nand.truth) f os i = logic f os i := by
  induction os generalizing i with
  | nil => rfl
  | cons o os ih =>
    cases i with
    | succ i => exact ih i
    | zero =>
      rw [eval,logic,Shared.Circuit.push,Shared.Circuit.push,ih,ih]

theorem eval_wires (s : Setup stock) (t : Twiddles) (f : ℕ → Cipher) (w : Sample)
    (os : List Op) (i : ℕ) :
    eval (nand (withRing s w.1) w.2.1 t w.2.2) f os i = wires s t f os w i := by
  induction os generalizing i with
  | nil => rfl
  | cons o os ih =>
    cases i with
    | succ i => exact ih i
    | zero =>
      rw [eval,Shared.Circuit.push,ih,ih]
      rfl

variable {n : ℕ} (bits : Fin (n+1) → Bool)

theorem reduce_mod (j : ℕ) :
    Fin.ofNat (n+1) (j % (n+1)) = Fin.ofNat (n+1) j := by
  apply Fin.ext
  exact Nat.mod_mod _ _

theorem logic_pair (os : List Op) (o : Op) :
    let f := Shared.Circuit.source bits
    logic f (code n os o) (root n os o).1 = logic f os o.1 ∧
    logic f (code n os o) (root n os o).2 = logic f os o.2 := by
  have hc : ∀ a b, Gate.nand.truth a b = Gate.nand.truth b a :=
    fun a b => by simp [Gate.truth,Bool.and_comm]
  have hh : ∀ j, Shared.Circuit.source bits (j%(n+1)) = Shared.Circuit.source bits j :=
    fun j => congrArg bits (reduce_mod j)
  simpa only [eval_logic] using right_pair _ _ hc n hh os o

theorem wires_pair (k : Secret) (m : Inputs (n+1)) (w : Sample) (t : Twiddles)
    (os : List Op) (o : Op) :
    let f := Circuit.inputs bits k m
    wires (secret k) t f (code n os o) w (root n os o).1 = wires (secret k) t f os w o.1 ∧
    wires (secret k) t f (code n os o) w (root n os o).2 = wires (secret k) t f os w o.2 := by
  have hh : ∀ j, Circuit.inputs bits k m (j%(n+1)) = Circuit.inputs bits k m j := by
    intro j
    simp only [Circuit.inputs,Shared.Circuit.source,reduce_mod]
  simpa only [eval_wires (secret k) t (Circuit.inputs bits k m) w] using
    right_pair _ _ (Layer.commute (withRing (secret k) w.1) w.2.1 t w.2.2) n hh os o

end Circuit.Cone
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
