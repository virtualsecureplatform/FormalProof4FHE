module
public import FormalProof4FHE.TFHE.PBSAcceptBound
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Accept
open Double Triple.Dormant
theorem preserved {N d B : ℕ} (g : List Op) (h : Inspect.checkProgram N d B g) :
    checkProgram N d B g := by
  rw [checkProgram,Bool.or_eq_true,Bool.and_eq_true]
  rw [Inspect.checkProgram,Bool.or_eq_true,Bool.and_eq_true] at h
  exact h.imp_left fun hp => ⟨hp.1,by
    simp only [passes,Bool.or_eq_true]
    exact Or.inl (Or.inr hp.2)⟩

theorem twelve86 {n : ℕ} (g : List Op) (hv : Program.valid (n+1) g)
    (h : ∀ i, Layer.depth (Program.program (n+1) g) i ≤ 12) :
    checkProgram (n+1) 86 g.length g :=
  preserved g (Inspect.twelve86 g hv h)

theorem linked_program {n d B : ℕ} (g : List Op) (hv : Program.valid (n+1) g)
    (hl : Fiber.linked (Program.program (n+1) g))
    (h : linked d g.length (Verifier.charge B)) : checkProgram (n+1) d B g := by
  rw [checkProgram,Bool.or_eq_true,Bool.and_eq_true,Bool.and_eq_true,Inspect.valid,
    Inspect.equivalent]
  refine Or.inl ⟨⟨decide_eq_true (by omega),hv⟩,?_⟩
  simp only [passes,Bool.or_eq_true,Program.length_program,Bool.and_eq_true,consecutive_iff]
  exact Or.inl (Or.inl (Or.inr (Or.inl ⟨hl,h⟩)))

theorem branching_program {n d B : ℕ} (g : List Op) (hv : Program.valid (n+1) g)
    (h : branch d B (Program.program (n+1) g)) : checkProgram (n+1) d B g := by
  rw [checkProgram,Bool.or_eq_true,Bool.and_eq_true,Bool.and_eq_true,Inspect.valid,
    Inspect.equivalent]
  refine Or.inl ⟨⟨decide_eq_true (by omega),hv⟩,?_⟩
  simp only [passes,Bool.or_eq_true]
  exact Or.inl (Or.inl (Or.inr (Or.inr h)))
end Circuit.Accept
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
