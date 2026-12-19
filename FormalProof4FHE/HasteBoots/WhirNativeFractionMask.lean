module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionPoints

@[expose] public section
/-! The running mask includes the constant and already bound coordinates.
Every positive power of each future Boolean coordinate averages to one half. -/
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionMask
open WhirGoldFour (K two)
open WhirGateCubic (Vec cut)
open WhirGateSteps (Msg horner)
open WhirGateLayout (maskValue ew)
open WhirGateMask (Cube point moment)
open WhirOtp (Memory pad)
open Finset
noncomputable section

variable {k : ℕ} (a : Memory) (base : ℕ) (z : Vec (k+1)) (i : Fin (k+1))

def coord (k j : ℕ) : Fin (k+1) := Fin.ofNat (k+1) (j/3)

theorem coordVal (j : ℕ) (h : j < 3*(k+1)) : (coord k j).val = j/3 :=
  Nat.mod_eq_of_lt (by omega)

def contribution (j : ℕ) := (z (coord k j))^(j%3+1) * pad a (base+4+4*j)

def running (l : ℕ) := pad a base + ∑ j ∈ range (3*l), contribution a base z j

def tail (off n : ℕ) := ∑ j ∈ range n, pad a (off+4*j)

def term (off : ℕ) (x : K) :=
  x * (pad a off + x*(pad a (off+4)+x*pad a (off+8)))

theorem initial : running a base z 0 = pad a base := by simp [running]

theorem block : ∑ j ∈ range 3, contribution a base z (3*i.val+j) =
    term a (base+4+12*i.val) (z i) := by
  have e (j : ℕ) (lt : j < 3) : coord k (3*i.val+j) = i := by
    apply Fin.ext
    rw [coordVal _ (by omega)]
    omega
  simp only [sum_range_succ,sum_range_zero,contribution,zero_add,e 0 (by decide),
    e 1 (by decide),e 2 (by decide),Nat.mul_add_mod,Nat.mod_eq_of_lt (by decide : 0 < 3),
    Nat.mod_eq_of_lt (by decide : 1 < 3),Nat.mod_eq_of_lt (by decide : 2 < 3)]
  rw [term,show base+4+4*(3*i.val+0) = base+4+12*i.val by omega,
    show base+4+4*(3*i.val+1) = base+4+12*i.val+4 by omega,
    show base+4+4*(3*i.val+2) = base+4+12*i.val+8 by omega]
  ring

theorem advance :
    running a base z (i.val+1) = running a base z i.val + term a (base+4+12*i.val) (z i) := by
  rw [running,running,Nat.mul_succ,sum_range_add,block,← add_assoc (pad a base)]

theorem full : maskValue a base (ew z) = running a base z (k+1) := by
  unfold maskValue running
  have eq (j : Fin (1+3*(k+1))) :
      ew z j * pad a (base+j.val*4) =
      (if j.val = 0 then pad a base else contribution a base z (j.val-1)) := by
    by_cases h : j.val = 0
    · simp [ew,h]
    rw [ew,dite_eq_right h,ite_eq_right h,contribution,
      coord,show (Fin.ofNat (k+1) ((j.val-1)/3)) =
        (⟨(j.val-1)/3,by omega⟩ : Fin (k+1)) from Fin.ext (Nat.mod_eq_of_lt (by omega)),
      show base+j.val*4 = base+4+4*(j.val-1) by omega]
  simp only [eq]
  rw [Fin.sum_univ_eq_sum_range (fun j => if j = 0 then pad a base else contribution a base z (j-1)),
    Nat.add_comm 1,sum_range_succ']
  simp [add_comm]

theorem averaged (x : K) :
    ∑ b : Cube (k+1), maskValue a base (ew (cut z i b x)) =
      2^(k+1) * (running a base z i.val + term a (base+4+12*i.val) x +
        2⁻¹ * tail a (base+4+12*i.val+12) (3*(k-i.val))) := by
  have curr (b : Cube (k+1)) :
      running a base (cut z i b x) (i.val+1) =
        running a base z i.val + term a (base+4+12*i.val) x := by
    rw [advance,cut,ite_eq_right (lt_irrefl i),ite_eq_left rfl]
    apply congrArg (· + _)
    unfold running
    apply congrArg (_ + ·)
    apply sum_congr rfl
    intro j hj
    have lt := mem_range.mp hj
    have h : coord k j < i := by
      change (coord k j).val < i.val
      rw [coordVal _ (by omega)]
      omega
    simp only [contribution,cut,ite_eq_left h]
  let start := 3*(i.val+1)
  let count := 3*(k-i.val)
  let part := fun (b : Cube (k+1)) (j : ℕ) => contribution a base (cut z i b x) (start+j)
  have future (j : ℕ) (hj : j ∈ range count) :
      ∑ b, part b j = 2^k * pad a (base+4+12*i.val+12+4*j) := by
    have lt := mem_range.mp hj
    have h : i < coord k (start+j) := by
      change i.val < (coord k (start+j)).val
      unfold start count at *
      rw [coordVal _ (by omega)]
      omega
    simp only [part,contribution,cut,ite_eq_right h.not_gt,ite_eq_right h.ne',
      ← sum_mul,moment,Nat.add_sub_cancel]
    rw [show base+4+4*(start+j) = base+4+12*i.val+12+4*j by unfold start; omega]
  have split (b : Cube (k+1)) :
      maskValue a base (ew (cut z i b x)) =
        running a base z i.val + term a (base+4+12*i.val) x + ∑ j ∈ range count, part b j := by
    rw [full,← curr b,running,running,show 3*(k+1) = start+count by unfold start count; omega,
      sum_range_add,← add_assoc]
  simp only [split,sum_add_distrib,sum_const,card_univ,Cube,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_bool,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [sum_comm (f := part),sum_congr rfl future,← mul_sum]
  change _ + (2:K)^k * tail a _ count = _
  rw [pow_succ,mul_add,← mul_assoc _ (2:K)⁻¹,mul_assoc _ 2 (2:K)⁻¹,mul_inv_cancel₀ two,mul_one,← mul_add]

def blind (off : ℕ) (constant scale : K) (p : Msg) : Msg :=
  ![scale*constant+p 0,scale*pad a off+p 1,scale*pad a (off+4)+p 2,scale*pad a (off+8)+p 3]

theorem blindValue (off : ℕ) (constant scale : K) (p : Msg) (x : K) :
    horner (blind a off constant scale p) x = horner p x + scale*(constant+term a off x) := by
  simp [blind,horner,term]
  ring

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionMask
