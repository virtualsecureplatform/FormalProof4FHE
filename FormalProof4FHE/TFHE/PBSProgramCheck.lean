module
public import FormalProof4FHE.TFHE.PBSProgramBudget
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Program
open Double Triple.Dormant Fiber
/-- Integer choices for Tilt.check. Every selected rate is rechecked. -/
def rates : ℕ → ℕ × ℕ × ℕ
  | 66 => (50,735,707)
  | 65 => (52,193,165)
  | 64 => (55,78,50)
  | 61 => (62,49,21)
  | _ => (0,0,0)

/-- N inputs, strict radius 1/d, joint budget B / 2^40.
The source list g is in forward execution order. -/
def check (N d B : ℕ) (g : List Op) : Bool :=
  let (k,c,a) := rates d
  decide (0 < N) && checkWith (Chronology.stepTest (N-1)) (N-1) d k c a g (B * 2^39)

variable {n d : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

theorem sound (B : ℕ) (g : List Op) (h : check (n+1) d B g) :
    (stockLaw rows (n+1)).real (Set.ofPred (failure bits t d g)) ≤ (B:ℝ)/2^40 := by
  have hh : checkWith (Chronology.stepTest n) n d (rates d).1 (rates d).2.1 (rates d).2.2 g (B * 2^39) :=
    by
      change (decide (0 < n+1) && checkWith (Chronology.stepTest n) n d (rates d).1 (rates d).2.1 (rates d).2.2 g (B * 2^39)) = true at h
      rw [Bool.and_eq_true] at h
      exact h.2
  refine (check_bound bits rows t _ Chronology.valid g _ hh).trans ?_
  push_cast
  exact le_of_eq (by ring)

theorem joint (g : List Op) (h : check (n+1) d 1 g) :
    (stockLaw rows (n+1)).real (Set.ofPred (failure bits t d g)) ≤ 1/2^40 := by
  simpa only [Nat.cast_one] using sound bits rows t _ _ h

theorem per_gate (g : List Op) (h : check (n+1) d g.length g) :
    (stockLaw rows (n+1)).real (Set.ofPred (failure bits t d g)) ≤ g.length / 2^40 :=
  sound bits rows t _ _ h

def xorNet : List Op := [(0,1),(0,2),(1,2),(3,4)]

theorem xor_layout : program 2 xorNet = Verified.diamond := by decide +kernel

theorem xor_check : check 2 65 1 xorNet := by decide +kernel

theorem xor_bound (b : Fin 2 → Bool) :
    (stockLaw rows 2).real (Set.ofPred (failure b t 65 xorNet)) ≤ 1/2^40 :=
  joint b rows t xorNet xor_check
end Circuit.Program
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
