module
public import FormalProof4FHE.TFHE.PBSMergeExperiment
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Merge
open Triple.Dormant
variable (t : Twiddles) (k : Key)

/-- Reconstruct the full ciphertext, including its mask. This uses the
original blind-rotation key. The switch table is absent from the replay. -/
theorem reconstruct (x : Cipher) :
    responseAt (secret k.1) t k.2 x = result t k (frame t k x) := by
  let s := secret k.1
  let r := k.2.2.2
  let u := maskOf k x
  let z := frame t k x
  let v := representative z.2
  let A := path s t k.2 x
  let B := reference s v z.1 (keyErrors r) t
  have hc : cell A = cell B := (pilot_cell s v z.1 _ t rfl).symm
  have ha : angle A.addr = angle B.addr := by
    have he : Stride.Same u v := Transport.same (bins z.2).symm
    have h₁ : A.addr.mask = lift u := as_vector t k x
    have h₂ : B.addr.mask = lift v := pilot_mask _ _ _ _
    funext i
    simp only [angle,h₁,h₂]
    exact he i
  rw [response_state]
  apply congrArg extractCipher
  refine state_congr k.2.1 A B rfl hc ?_
  intro i old w
  exact same_step s t r A.addr B.addr ha (Eq.trans (show A.addr.key = s.key from rfl)
    (show s.key = B.addr.key from rfl)) i old w

variable (b : Fin 1 → Bool)
def state (i : ℕ) (k : Key) (m : Inputs 1) : Frame :=
  frame t k (request (secret k.1) t (Circuit.inputs b k.1 m) k.2 (chain i) (0,0))

theorem wire (i : ℕ) (m : Inputs 1) :
    wires (secret k.1) t (Circuit.inputs b k.1 m) (chain (i+1)) k.2 0 =
      result t k (state t b i k m) := by
  rw [chain_step,response_eq,reconstruct]
  rfl

def advanceState (z : Frame) :=
  frame t k (Native.combine .nand (result t k z) (result t k z))

theorem transition (i : ℕ) (m : Inputs 1) :
    state t b (i+1) k m = advanceState t k (state t b i k m) := by
  rw [state,request]
  simp only [wire]
  rfl

theorem stable (i : ℕ) (k : Key) (x y : Inputs 1)
    (h : state t b i k x = state t b i k y) :
    state t b (i+1) k x = state t b (i+1) k y := by
  rw [transition,transition,h]
end Circuit.Merge
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
