module
public import FormalProof4FHE.TFHE.PBSPanelTrace
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Panel
open Triple.Dormant Nibble
variable (t : Twiddles) (k : Response.Fixed) (V : SwitchMasks)
open Response (attach)
abbrev Bits := Fin 28 → Bool
abbrev Noise := Fin 28 → Word
variable (bits : Bits) (e : Noise)

def initial := Stair.request (secret k.1) (Shared.Circuit.source bits 0) (e 0) (Stair.row 0)
def returned := output t k V (initial k bits e)

def inputsFor (y : Cipher) (g : Suffix → Col) : MasksIn 28 :=
  Fin.cons (Stair.address (Stair.row 0)) (portion y g)

def trace (m : MasksIn 28) := log t k V (Circuit.inputs bits k.1 (m,e))

theorem input_request (m : MasksIn 28) (j : Fin 28) :
    Stair.current (Circuit.inputs bits k.1 (m,e)) j.val =
      twice (encrypt (secret k.1) (rightMask (m j)) (Shared.Circuit.source bits j.val) (e j)) := by
  have hi : Fin.ofNat (27+1) j.val = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
  simp only [Stair.current,Circuit.inputs,hi,twice]

variable (y : Cipher) (g : Suffix → Col)
def side (j : Col) :=
  twice (encrypt (secret k.1) (rightMask (portion y g j))
    (Shared.Circuit.source bits (j.val+1)) (e j.succ))

theorem primary :
    Stair.current (Circuit.inputs bits k.1 (inputsFor y g,e)) 0 = initial k bits e := by
  exact input_request k bits e (inputsFor y g) 0

theorem secondary (j : Col) :
    Stair.current (Circuit.inputs bits k.1 (inputsFor y g,e)) (j.val+1) =
      side k bits e y g j := by
  have he := input_request k bits e (inputsFor y g) j.succ
  rw [inputsFor,Fin.cons_succ] at he
  exact he

theorem achievable (h : ¬Four.sparse (twice (returned t k V bits e))) :
    ∃ m, separate (trace t k V bits e m) := by
  let a := initial k bits e
  let z := returned t k V bits e
  have hx : alone a := alone_first _ _ _
  obtain ⟨u,hu⟩ := color a (twice z) h hx
  let M := inputsFor z u
  let f := Circuit.inputs bits k.1 (M,e)
  have he : Stair.current f 0 = a := primary k bits e z u
  have hr : listed (log t k V f).log a (side k bits e z u) :=
    ⟨(submitted t k V f).1.trans he,
      fun j => ((submitted t k V f).2 j).trans (secondary k bits e z u j)⟩
  have hq : Hybrid.query (log t k V f).regs again = twice z := by
    rw [query,he]
    rfl
  have hg : grouped (twice z) (side k bits e z u) u := fun j i r => digits _ _ _ _ _ _ i r
  exact ⟨M,works hr hq (active_first _ _ _) hg hu⟩
end Circuit.Panel
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
