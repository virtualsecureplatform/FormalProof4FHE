module
public import FormalProof4FHE.TFHE.PBSResponseTrim
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Hybrid
open Triple.Dormant
open Merge (Frame)
open Response (attach)
open Shared.Circuit (push)
variable (t : Twiddles) (d : ℕ) (k : Response.Fixed)

abbrev Bits := ℕ → Bool
abbrev Registers := ℕ → Cipher

def query (f : Registers) (o : Op) := Native.combine .nand (f o.1) (f o.2)

def bit (v : Bits) (o : Op) := Gate.nand.truth (v o.1) (v o.2)
def update (v : Bits) (o : Op) : Bits := push (bit v o) v

def frame (f : Registers) (o : Op) (W : SwitchMasks) :=
  Merge.frame t (attach k W) (query f o)

def ciphertext (y : Frame) := Merge.result t (attach k 0) y

def next (f : Registers) (y : Frame) : Registers :=
  push (ciphertext t k y) f

def step (f : Registers) (o : Op) (W : SwitchMasks) : Registers :=
  next t k f (frame t k f o W)

def right (v : Bits) (f : Registers) (i : ℕ) :=
  Aggregate.close (secret k.1) d (f i) (v i)

def accepts (v : Bits) (f : Registers) (o : Op) (y : Frame) :=
  active (query f o) ∧ right d k (update v o) (next t k f y) 0

def keep (v : Bits) (f : Registers) (o : Op) (W : SwitchMasks) :=
  accepts t d k v f o (frame t k f o W)

def run (f : Registers) (os : List Op) (W : SwitchMasks) :=
  wires (secret k.1) t f os (k.2.1,W,k.2.2)

theorem run_cons (f : Registers) (os : List Op) (o : Op) (W : SwitchMasks) :
    run t k f (o::os) W = step t k (run t k f os W) o W := by
  funext i
  cases i with
  | zero =>
    unfold run
    rw [response_eq]
    exact Merge.reconstruct t (attach k W) _
  | succ i => simp only [run,wires,execute,step,next,push]

theorem logic_cons (v : Bits) (os : List Op) (o : Op) :
    logic v (o::os) = update (logic v os) o := rfl
end Circuit.Hybrid
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
