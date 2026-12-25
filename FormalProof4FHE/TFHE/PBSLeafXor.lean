module
public import FormalProof4FHE.TFHE.PBSLeafBranches
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Leaf
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
open Shared.Circuit (push source)
variable (b : Fin 2 → Bool) (t : Twiddles) (rows : RowLaws stock)

theorem four (v : ℕ → Bool) (m : ℕ) :
    logic v (arms (m+4)) 0 = logic v (arms m) 0 ∧
    logic v (arms (m+4)) 1 = logic v (arms m) 1 := by
  rw [arms,logic,arms,logic,arms,logic,arms,logic]
  simp [push,Gate.truth]

theorem same (v : ℕ → Bool) (m : ℕ) :
    logic v (arms (4*m)) 0 = logic v (arms 0) 0 ∧
    logic v (arms (4*m)) 1 = logic v (arms 0) 1 := by
  induction m with
  | zero => exact ⟨rfl,rfl⟩
  | succ m ih =>
    rw [Nat.mul_succ]
    exact ⟨(four v (4*m)).1.trans ih.1,(four v (4*m)).2.trans ih.2⟩

theorem truth (m : ℕ) : logic (source b) (join (4*m)) 0 = (b 0 != b 1) := by
  rw [join,Cone.gate_logic,(same (source b) m).1,(same (source b) m).2]
  change Gate.nand.truth (Gate.nand.truth (Gate.nand.truth (b 0) (b 1)) (b 1))
    (Gate.nand.truth (Gate.nand.truth (b 0) (b 1)) (b 0)) = _
  cases b 0 <;> cases b 1 <;> decide

def failed (d m : ℕ) (v : Batch 2) :=
  let x := wires (secret v.1) t (Circuit.inputs b v.1 v.2.1) (join (4*m)) v.2.2 0
  decodeWord (readPhase (secret v.1) x) ≠ (b 0 != b 1) ∨
    Tilt.failure b t d (join (4*m)) v

theorem sound (d m : ℕ) (v : Batch 2) (h : failed b t d m v) :
    Tilt.failure b t d (join (4*m)) v := by
  rcases h with hh|hh
  · refine ⟨0,by simp [join],fun he => hh ?_⟩
    exact he.1.trans (truth b m)
  exact hh

/-- Reconvergent XOR with 2,556 self-NANDs on each arm. -/
theorem xor5116 :
    (stockLaw rows 2).real (Set.ofPred (failed b t 55 1278)) ≤ 1/2^40 := by
  refine (measureReal_mono ?_).trans
    (once55 t b rows (join (4*1278)) (join_ok _).1 (relax _ _ (by decide))
      (by rw [join,List.length_cons,size];decide))
  exact fun v h => sound b t _ _ v h

/-- The two arms have a common first NAND and a common key. -/
theorem xor5176 :
    (stockLaw rows 2).real (Set.ofPred (failed b t 55 1293)) ≤ 5176/2^40 := by
  have hn : (join (4*1293)).length = 5176 := by rw [join,List.length_cons,size]
  refine (measureReal_mono ?_).trans
    ((through55 t b rows (join (4*1293)) (join_ok _).1 (relax _ _ (by decide)) hn.le).trans_eq ?_)
  · exact fun v h => sound b t _ _ v h
  rw [hn,mul_one_div,Nat.cast_ofNat]
end Circuit.Leaf
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
