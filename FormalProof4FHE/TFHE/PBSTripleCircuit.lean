module
public import FormalProof4FHE.TFHE.PBSTripleLaw
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected
open scoped BigOperators Fin.CommRing
noncomputable section

namespace Triple
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096
variable (t : Twiddles) (reuse i j k l : Bool) (v : Sample)

def bit (reuse i j k l : Bool) := if reuse then Gate.nand.truth i j else Gate.nand.truth k l

def wires :=
  pair (withRing (setup v.1.1) v.1.2.1) t v.2.1 (branch v.1.1 v.2 false i j)
    (branch v.1.1 v.2 true k l) reuse v.1.2.2

def result3 :=
  let z := wires t reuse i j k l v
  nand (withRing (setup v.1.1) v.1.2.1) v.1.2.2.2.2 t v.2.1 z.1 z.2

def target := Gate.nand.truth (Gate.nand.truth i j) (bit reuse i j k l)

def parentFail :=
  let z := wires t reuse i j k l v
  inside (setup v.1.1) z.1 (Gate.nand.truth i j) ∧
  inside (setup v.1.1) z.2 (bit reuse i j k l) ∧
  ¬ inside (setup v.1.1) (result3 t reuse i j k l v) (target reuse i j k l)

theorem wires_eq :
    wires t reuse i j k l v =
      (result t .nand i j (gate false v), if reuse then result t .nand i j (gate false v)
        else result t .nand k l (gate true v)) := by
  unfold wires pair out nand result sampledKey operands
  simp only [gate,order,Equiv.coe_fn_mk,setup,branch,left,right,Option.getD_some,
    Bool.false_eq_true,ite_false,ite_true,Equiv.apply_symm_apply]
  rfl

theorem shared : sampledKey t (gate false v) = sampledKey t (gate true v) := by
  simp only [sampledKey,gate,order,Equiv.coe_fn_mk,Bool.false_eq_true,ite_false,ite_true,
    Equiv.apply_symm_apply]
  rfl

theorem eval_eq :
    result3 t reuse i j k l v = evaluate t .nand (sampledKey t (gate false v))
      (result t .nand i j (gate false v))
      (if reuse then result t .nand i j (gate false v) else result t .nand k l (gate true v)) := by
  unfold result3
  rw [wires_eq]
  simp only [nand,sampledKey,gate,order,Equiv.coe_fn_mk,Bool.false_eq_true,ite_false,
    ite_true,Equiv.apply_symm_apply]
  rfl

theorem child_good (side : Bool) (h : ¬ childFail t side i j v) :
    inside (setup v.1.1) (result t .nand i j (gate side v)) (Gate.nand.truth i j) := by
  have hh : Within (outputPhase t .nand i j (gate side v)).val
      (encodeWord (Gate.nand.truth i j)) (1/44) :=
    of_not_not fun hn => h (Or.inr (Or.inl hn))
  have he : ((outputPhase t .nand i j (gate side v)).val:ℤ) ≡
      Native.phase (setup v.1.1) (result t .nand i j (gate side v)) [ZMOD 2^32] := by
    change ((BitVec.ofInt 32 (Native.phase (baseSetup (gate side v).1) _)).toNat:ℤ) ≡ _ [ZMOD 2^32]
    rw [Native.unsigned,Int.ModEq,Int.emod_emod]
    cases side <;> rfl
  obtain ⟨z,hz,ht⟩ := (Native.close_congr he).mp hh
  exact ⟨z,hz,ht.trans (by norm_num)⟩

end Triple
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct
