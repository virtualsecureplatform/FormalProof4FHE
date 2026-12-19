module
public import FormalProof4FHE.TFHE.PBSResponseColumns
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Response
open Triple.Dormant
open Merge (Key Frame state advanceState result good)
variable (rows : RowLaws stock) (t : Twiddles) (b : Fin 1 → Bool)
local notation "μ" => Merge.keys rows
local notation "ν" => inputLaw rows 1

def read (a : AddressData stock) : Frame :=
  (((-nearest (a.body - a.correction.tdiv 2) 5:ℤ) : Fin 2048),
    Transport.angles (fun i => (a.mask i : Z)))

variable (k : Fixed) (W : SwitchMasks)

theorem read_eq (ct : Cipher) :
    read (addr (withRing (secret k.1) k.2.1) (keyErrors k.2.2) ct W) =
      Merge.frame t (attach k W) ct := rfl

theorem change (e : Fin 1 → Word) (d : Direction) (u : Vector) (m : MasksIn 1) :
    state t b 0 (attach k (W + move d u)) (Edge.translate b (k.1,k.2.1) e d u m,e) =
      state t b 0 (attach k W) (m,e) := by
  let s := withRing (secret k.1) k.2.1
  let c : Child := ⟨(m 0).2,Shared.Circuit.source b 0,e 0,none⟩
  let q := Triple.adjust s c d u (m 0).1
  have he : addr s (keyErrors k.2.2) (Triple.input s c q) (W + move d u) =
      addr s (keyErrors k.2.2) (Triple.input s c (m 0).1) W := by
    apply (Triple.shifted s c (m 0).1 _).cancel
    simp only [coeff,Triple.rear_fixed s c (m 0).1 0]
  exact congrArg read he
end Circuit.Response
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
