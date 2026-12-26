module
public import FormalProof4FHE.TFHE.PBSMergeResponse
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Merge
open Triple.Dormant
abbrev Off := RoundIdx → Fin 2048

def perturb (a : Off) : Vector := fun i => ⟨32 * (a i).val,by omega⟩
def permute (a : Off) : Equiv.Perm (MasksIn 1) :=
  Equiv.piCongrRight fun _ =>
    (Triple.shift ⟨0,false,0,none⟩ (perturb a)).prodCongr (Equiv.refl _)

variable (t : Twiddles) (b : Fin 1 → Bool) (k : Key)

def initial (m : Inputs 1) :=
  Native.combine .nand (Circuit.inputs b k.1 m 0) (Circuit.inputs b k.1 m 0)

theorem action (m : Inputs 1) (a : Off) :
    maskOf k (initial b k (permute a m.1,m.2)) =
      maskOf k (initial b k m) + perturb a := by
  let c : Child := ⟨(m.1 0).2,Shared.Circuit.source b 0,m.2 0,none⟩
  funext i
  exact (Triple.shifted (withRing (secret k.1) k.2.1) c (m.1 0).1 (perturb a)).addr_shift
    (keyErrors k.2.2.2) k.2.2.1 (some i)

theorem different (m : Inputs 1) (a a' : Off)
    (h : state t b 0 k (permute a m.1,m.2) = state t b 0 k (permute a' m.1,m.2)) :
    a = a' := by
  have he := congrArg Prod.snd h
  change Transport.angles (maskOf k (initial b k (permute a m.1,m.2))) =
    Transport.angles (maskOf k (initial b k (permute a' m.1,m.2))) at he
  rw [action,action] at he
  funext i
  apply Fin.ext
  have ht := congrArg Fin.val (congrFun he i)
  simp only [Transport.angles,Pi.add_apply,Fin.val_add,perturb] at ht
  have hv := (maskOf k (initial b k m) i).isLt
  have hx := (a i).isLt
  have hy := (a' i).isLt
  omega

theorem point (r : Fin 1 → Word) (z : Frame) :
    (𝔼 x, flag (state t b 0 k (x,r) = z)) ≤ 1/(Fintype.card Off:ℝ) := by
  apply perm_bound _ permute
  intro m
  exact Five.unique_bound _ fun a a' h h' => different t b k (m,r) a a' (h.trans h'.symm)
end Circuit.Merge
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
