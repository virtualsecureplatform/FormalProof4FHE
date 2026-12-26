module
public import FormalProof4FHE.TFHE.PBSRotorStep
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Rotor
open Double Triple.Dormant Transcript
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 7000000
set_option exponentiation.threshold 48000

theorem first : ∀ x y : C, get 1 x y = if (0,0) = (x,y) then 1 else 0 := by
  decide +kernel

theorem initial : ∀ j : Fin 15, agrees (base j) (base (j.val+1)) 1 := by
  unfold agrees
  decide +kernel

theorem check3 : ∀ a : Fin 3, checker 2620000000 15 4 ⟨a.val+3,by omega⟩ := by
  unfold checker agrees
  decide +kernel

theorem check6 : ∀ a : Fin 3, checker 2620000000 15 4 ⟨a.val+6,by omega⟩ := by
  unfold checker agrees
  decide +kernel

theorem check9 : ∀ a : Fin 3, checker 2620000000 15 4 ⟨a.val+9,by omega⟩ := by
  unfold checker agrees
  decide +kernel

theorem check12 : ∀ a : Fin 3, checker 2620000000 15 4 ⟨a.val+12,by omega⟩ := by
  unfold checker agrees
  decide +kernel

theorem check15 : ∀ a : Fin 3, checker 2620000000 15 4 ⟨a.val+15,by omega⟩ := by
  unfold checker agrees
  decide +kernel

theorem check18 : ∀ a : Fin 3, checker 2620000000 15 4 ⟨a.val+18,by omega⟩ := by
  unfold checker agrees
  decide +kernel

theorem check21 : ∀ a : Fin 3, checker 2620000000 15 4 ⟨a.val+21,by omega⟩ := by
  unfold checker agrees
  decide +kernel

theorem check24 : ∀ a : Fin 3, checker 2620000000 15 4 ⟨a.val+24,by omega⟩ := by
  unfold checker agrees
  decide +kernel

theorem check27 : ∀ a : Fin 3, checker 2620000000 15 4 ⟨a.val+27,by omega⟩ := by
  unfold checker agrees
  decide +kernel

theorem check2 : checker 645833859 6 12 2 := by
  unfold checker agrees
  decide +kernel

theorem check30 : checker 645833859 6 12 30 := by
  unfold checker agrees
  decide +kernel
end Circuit.Rotor
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
