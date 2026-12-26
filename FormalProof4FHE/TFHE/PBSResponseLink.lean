module
public import FormalProof4FHE.TFHE.PBSResponsePoint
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
variable (d : ℕ) (k : Fixed) (z : Frame)

def query := Merge.follow t z k.1 k.2.1 k.2.2
def successor (W : SwitchMasks) := advanceState t (attach k W) z

def keep (y : Frame) :=
  active (query t k z) ∧ Backward.allowed t d (attach k 0) z ∧
    ¬(ActiveKey (secret k.1) ∧ ∃ i, Backward.fits t d (attach k 0) z i ∧
      ¬ Backward.fits t d (attach k 0) y (Gate.nand.truth i i))

theorem keep_iff (W : SwitchMasks) :
    keep t d k z (successor t k z W) ↔ active (query t k z) ∧
      Backward.allowed t d (attach k W) z ∧ ¬Backward.bad t d (attach k W) z := Iff.rfl

def edge (y : Frame) (W : SwitchMasks) :=
  keep t d k z y ∧ successor t k z W = y

theorem edge_sum (W : SwitchMasks) (f : Frame → ℝ) :
    (∑ y, flag (edge t d k z y W) * f y) =
      flag (keep t d k z (successor t k z W)) * f (successor t k z W) := by
  classical
  rw [Finset.sum_eq_single (successor t k z W)]
  · simp only [edge,and_true]
  · intro y _ h
    rw [flag_false (fun he => h he.2.symm),zero_mul]
  simp

/-- Average a single response, holding the secret, ring tape and
all evaluation-key errors fixed. The rows need not sum to one. -/
def kernel (y : Frame) := 𝔼 W, flag (edge t d k z y W)

theorem nonneg (y : Frame) : 0 ≤ kernel t d k z y :=
  Finset.expect_nonneg fun _ _ => flag_nonneg _

theorem row : ∑ y, kernel t d k z y ≤ 1 := by
  have ht (W : SwitchMasks) : ∑ y, flag (edge t d k z y W) ≤ 1 := by
    have he := edge_sum t d k z W (fun _ => 1)
    simp only [mul_one] at he
    rw [he]
    exact monoFlag (b := True) (fun _ => trivial) |>.trans_eq (flag_true trivial)
  unfold kernel
  rw [← Finset.expect_sum_comm]
  exact Finset.expect_le Finset.univ_nonempty fun W _ => ht W

theorem atom_le (y : Frame) : kernel t d k z y ≤ cap := by
  by_cases ha : active (query t k z)
  · refine (Finset.expect_le_expect fun W _ => monoFlag fun h =>
      show successor t k z W = y from h.2).trans ?_
    exact atom t k (query t k z) ha y
  simp only [kernel,edge,keep,ha,false_and,flag_false not_false,Fintype.expect_const]
  exact cap_pos.le
end Circuit.Response
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
