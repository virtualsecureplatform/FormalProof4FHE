module
public import FormalProof4FHE.TFHE.PBSPolarPrices
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Aperture
open Triple.Dormant Response
open Merge (Key Frame state advanceState result good)
variable (rows : RowLaws stock) (t : Twiddles) (b : Fin 1 → Bool)
local notation "μ" => Merge.keys rows
local notation "ν" => inputLaw rows 1
variable (s : Setup stock) (x : Errors stock) (c : Cipher)

theorem correction (W : SwitchMasks) :
    (addr s x c W).correction = Polar.residue (mask s x c W) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  exact congrArg (fun v => roundingError v 5) (addr_val s x c W (some i)).symm

theorem phase (W V : SwitchMasks) :
    (addr s x c W).body - (addr s x c V).body ≡
    Polar.dot s (mask s x c W) - Polar.dot s (mask s x c V) [ZMOD 65536] := by
  have h := (Response.invariant _ (translation s x c) W).trans (Response.invariant _ (translation s x c) V).symm
  unfold lowPhase at h
  apply CellShift.cast
  rw [Int.cast_sub,Int.cast_sub,Polar.dot_cast,Polar.dot_cast]
  change ((addr s x c W).body:Z) - changeAt s (mask s x c W) none =
    ((addr s x c V).body:Z) - changeAt s (mask s x c V) none at h
  refine sub_eq_zero.mp ?_
  rw [show ((addr s x c W).body:Z) = _ from (sub_eq_iff_eq_add.mp h)]
  abel

theorem bound (W V : SwitchMasks)
    (h : Response.read (addr s x c W) = Response.read (addr s x c V)) :
    Polar.rank s (mask s x c W) ≤ Polar.rank s (mask s x c V) + 64 := by
  have he := congrArg Prod.fst h
  simp only [Response.read,correction] at he
  exact Polar.window s he (congrArg Prod.snd h) (phase s x c W V)
end Circuit.Aperture
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
