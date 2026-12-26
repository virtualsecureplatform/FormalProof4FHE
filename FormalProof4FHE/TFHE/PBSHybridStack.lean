module
public import FormalProof4FHE.TFHE.PBSHybridGate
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
variable (v : Bits) (f : Registers)

theorem read_run (os : List Op) (W : SwitchMasks) (i : ℕ) :
    run t k f os W (os.length+i) = f i := by
  induction os with
  | nil => simp [run,wires,execute]
  | cons o os ih =>
    rw [run_cons,List.length_cons,Nat.succ_add]
    exact ih

theorem read_bit (os : List Op) (i : ℕ) :
    logic v os (os.length+i) = v i := by
  induction os with
  | nil => simp [logic]
  | cons o os ih =>
    rw [logic_cons,List.length_cons,Nat.succ_add]
    exact ih

theorem run_append (os : List Op) (o : Op) (W : SwitchMasks) :
    run t k f (os ++ [o]) W = run t k (step t k f o W) os W := by
  induction os with
  | nil => rw [List.nil_append,run_cons];rfl
  | cons a os ih =>
    rw [List.cons_append,run_cons,run_cons,ih]

theorem bit_append (os : List Op) (o : Op) :
    logic v (os ++ [o]) = logic (update v o) os := by
  induction os with
  | nil => rfl
  | cons a os ih =>
    rw [List.cons_append,logic_cons,logic_cons,ih]

def fails (os : List Op) (W : SwitchMasks) :=
  ∃ i < os.length, ¬right d k (logic v os) (run t k f os W) i

theorem split (os : List Op) (o : Op) (W : SwitchMasks) :
    fails t d k v f (os ++ [o]) W ↔
      ¬right d k (update v o) (step t k f o W) 0 ∨
        fails t d k (update v o) (step t k f o W) os W := by
  have he : right d k (logic (update v o) os) (run t k (step t k f o W) os W) os.length ↔
      right d k (update v o) (step t k f o W) 0 := by
    have hr := read_run t k (step t k f o W) os W 0
    have hl := read_bit (update v o) os 0
    simp only [Nat.add_zero] at hr hl
    rw [right,hr,hl]
    rfl
  rw [fails,run_append,bit_append,List.length_append,List.length_singleton]
  constructor
  · rintro ⟨i,hi,h⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hl | rfl
    · exact Or.inr ⟨i,hl,h⟩
    exact Or.inl (fun hx => h (he.mpr hx))
  rintro (h|⟨i,hi,h⟩)
  · exact ⟨_,Nat.lt_succ_self _,fun hx => h (he.mp hx)⟩
  exact ⟨i,by omega,h⟩
end Circuit.Hybrid
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
