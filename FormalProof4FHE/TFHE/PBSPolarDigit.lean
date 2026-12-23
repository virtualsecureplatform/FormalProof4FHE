module
public import FormalProof4FHE.TFHE.PBSPeakInterval
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Polar
open Triple.Dormant
open Merge (Frame Key maskOf)
variable (s : Setup stock)

/-- A discarded residue or its reflection, according to the secret.
At a fixed rounded angle either choice recovers the original mask. -/
def digit (b : Bool) (x : Z) : Fin 32 :=
  let u := (x.val+16)%32
  ⟨if b then u else 31-u,by split <;> omega⟩

def code (u : Vector) : Peak.Box 630 := fun i => digit (s.key i) (u i)

theorem recover {u v : Vector} (he : Transport.angles u = Transport.angles v)
    (hc : code s u = code s v) : u = v := by
  funext i
  apply Fin.ext
  have hh := congrArg Fin.val (congrFun hc i)
  have hp := congrArg Fin.val (congrFun he i)
  simp only [Transport.angles] at hp
  simp only [code,digit] at hh
  split at hh <;> omega
end Circuit.Polar
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
