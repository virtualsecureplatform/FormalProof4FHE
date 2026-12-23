module
public import FormalProof4FHE.TFHE.PBSParitySequence
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Parity
open Triple.Dormant Double Fiber
open Hybrid (Registers Bits)
variable (t : Twiddles) (k : Response.Fixed) (f : Registers) (W : SwitchMasks)

theorem trace_subset (d : ℕ) (v : Bits) (os : List Op)
    (x : Cipher × Merge.Frame) (hx : x ∈ Stopped.trace t d k v f W os) :
    x.1 ∈ prior (secret k.1) t f (k.2.1,W,k.2.2) os := by
  induction os with
  | nil => simp [Stopped.trace] at hx
  | cons o os ih =>
    rw [Stopped.trace] at hx
    rw [prior,List.mem_cons]
    split at hx
    · exact Or.inr (ih hx)
    rcases List.mem_cons.mp hx with rfl|h
    · exact Or.inl rfl
    exact Or.inr (ih h)

theorem split (a : Op) (tail : List Op) :
    prior (secret k.1) t f (k.2.1,W,k.2.2) (tail ++ [a]) =
      prior (secret k.1) t (Hybrid.step t k f a W) (k.2.1,W,k.2.2) tail ++ [Hybrid.query f a] := by
  induction tail with
  | nil => rfl
  | cons o os ih =>
    rw [List.cons_append,prior,prior,ih,List.cons_append]
    have he : wires (secret k.1) t f (os ++ [a]) (k.2.1,W,k.2.2) =
        wires (secret k.1) t (Hybrid.step t k f a W) os (k.2.1,W,k.2.2) := Hybrid.run_append t k f os a W
    rw [request,request,he]

theorem first (cs : List Cipher) (c : Cipher) (h : History.independent (cs ++ [c])) :
    Free ⟨cs,c⟩ := by
  induction cs with
  | nil => exact h.1
  | cons x cs ih =>
    obtain ⟨⟨u,hu,hx⟩,hp⟩ := h
    obtain ⟨a,ha,he⟩ := ih hp
    change coeff c a = 1 at he
    change coeff x u = 1 at hx
    change nullOn (cs ++ [c]) u at hu
    have hc : coeff c u = 0 := hu c (by simp)
    refine ⟨History.adjust a u (-(coeff x a)),?_,?_⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · rw [linear,hx];ring
      rw [linear,ha _ hy,hu _ (by simp [hy])];ring
    change coeff c _ = 1
    rw [linear,he,hc,mul_zero,add_zero]
end Circuit.Parity
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
