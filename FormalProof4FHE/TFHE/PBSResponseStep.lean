module
public import FormalProof4FHE.TFHE.PBSResponseProject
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

def stop (j : ℕ) (W : SwitchMasks) :=
  Backward.bad t d (attach k W) z ∨
    (Merge.silent t z (attach k W) ∧
      Backward.move (advanceState t) (Backward.bad t d) (Backward.allowed t d)
        (Backward.danger t d j) (attach k W) z)

theorem step (j : ℕ) (W : SwitchMasks) :
    reached t d k (j+1) z W = flag (stop t d k z j W) +
      flag (keep t d k z (successor t k z W)) * reached t d k j (successor t k z W) W := by
  by_cases h : active (query t k z)
  · have hh : ¬Merge.silent t z (attach k W) := fun h' => h' h
    rw [reached,Window.visits,Backward.danger,Backward.start,stop,keep_iff]
    simp only [hh,false_and,or_false,h,true_and]
    congr 1
    by_cases hs : Backward.allowed t d (attach k W) z ∧ ¬Backward.bad t d (attach k W) z
    · rw [flag_true hs,one_mul]
      simp only [Backward.move,hs,true_and,not_false_eq_true]
      rfl
    rw [flag_false hs,zero_mul,flag_false (fun ha => hs ha.1)]
  have hh : Merge.silent t z (attach k W) := h
  simp only [keep_iff,h,false_and,flag_false not_false,zero_mul,add_zero]
  rw [reached,Window.visits]
  refine congrArg flag (propext ?_)
  simp only [stop,hh,true_and,Backward.move,Backward.danger,Backward.reach]
  by_cases he : Backward.bad t d (attach k W) z <;> simp [he]

def charge (j : ℕ) := 𝔼 W, flag (stop t d k z j W)

def first (j : ℕ) := 𝔼 W, flag (keep t d k z (successor t k z W)) *
  reached t d k j (successor t k z W) W

theorem decompose (j : ℕ) : future t d k (j+1) z = charge t d k z j + first t d k z j := by
  unfold future charge first
  simp only [step,Finset.expect_add_distrib]
end Circuit.Response
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
