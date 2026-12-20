module
public import FormalProof4FHE.TFHE.PBSScalarDraw
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Scalar
open Triple.Dormant Response
open Merge (Key Frame state advanceState result good)
variable (rows : RowLaws stock) (t : Twiddles) (b : Fin 1 → Bool)
local notation "μ" => Merge.keys rows
local notation "ν" => inputLaw rows 1
variable (d : ℕ) (k : Response.Fixed) (z : Frame)

local notation "κ" => attach k 0

open scoped Classical

def project (g : Z × Bool → ℝ) (y : Frame) :=
  if h : active (Response.query t k y) ∧ Backward.allowed t d κ y then
    let i := h.2.2.choose
    g (phase k (Response.query t k y),Gate.nand.truth i i)
  else 0

theorem factor (hd : 42 ≤ d) (f : Frame → ℝ) :
    (∑ y, Response.kernel t d k z y * f y) =
    project t d k (rowValue t d k f) z := by
  unfold project
  split
  next h => exact as_row t d k z hd h.2.1 h.1 h.2.2.choose_spec f
  next h =>
    have hn (y) : ¬Response.keep t d k z y := fun hy => h ⟨hy.1,hy.2.1⟩
    rw [apply_kernel]
    simp only [flag_false (hn _),zero_mul,Fintype.expect_const]

/-- A linear action on just 65,536 phase words and two bit labels. -/
def step (g : Z × Bool → ℝ) := rowValue t d k (project t d k g)

def iterate (f : Frame → ℝ) : ℕ → Z × Bool → ℝ
  | 0 => rowValue t d k f
  | n+1 => step t d k (iterate f n)

theorem offset_step (f : Frame → ℝ) (i : ℕ) :
    iterate t d k f (i+1) =
      iterate t d k (project t d k (rowValue t d k f)) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [iterate,ih]
    rfl
end Circuit.Scalar
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
