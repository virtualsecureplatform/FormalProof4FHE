module
public import FormalProof4FHE.TFHE.PBSFringeCheck
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Fringe
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
theorem preserved {N d B : ℕ} (g : List Op) (h : Accept.checkProgram N d B g) :
    checkProgram N d B g := by
  simp only [Accept.checkProgram,checkProgram,Bool.or_eq_true,Bool.and_eq_true,passes] at h ⊢
  exact h.imp_left fun h => ⟨h.1,Or.inl (Or.inr h.2)⟩

theorem at_radius {n d m : ℕ} (g : List Op) (hv : Program.valid (n+1) g)
    (h : g.length ≤ m) (hc : 42 ≤ d ∧ d ≤ (Compensated.request d).1 ∧
       55 ≤ (Compensated.request d).1 ∧ m ≤ 2547)
    (hs : each (Compensated.request d).2 m ≤ 1/2^40) :
    checkProgram (n+1) d g.length g := by
  rw [checkProgram,Bool.or_eq_true,Bool.and_eq_true,Bool.and_eq_true,Inspect.valid,
    Inspect.equivalent]
  refine Or.inl ⟨⟨decide_eq_true (by omega),hv⟩,?_⟩
  simp only [passes,Bool.or_eq_true,Program.length_program]
  refine Or.inl (Or.inl ?_)
  rw [whole,Bool.and_eq_true,cost]
  exact ⟨decide_eq_true ⟨hc.1,hc.2.1,hc.2.2.1,h.trans hc.2.2.2⟩,
    decide_eq_true (Inspect.enough _ _ ((price_mono _ h (by omega)).trans hs) le_rfl)⟩

theorem gate84 {n : ℕ} (g : List Op) (hv : Program.valid (n+1) g)
    (h : g.length ≤ 2539) : checkProgram (n+1) 84 g.length g :=
  at_radius g hv h (by decide) (by decide +kernel)

theorem gate85 {n : ℕ} (g : List Op) (hv : Program.valid (n+1) g)
    (h : g.length ≤ 2538) : checkProgram (n+1) 85 g.length g :=
  at_radius g hv h (by decide) (by decide +kernel)

theorem gate86 {n : ℕ} (g : List Op) (hv : Program.valid (n+1) g)
    (h : g.length ≤ 2530) : checkProgram (n+1) 86 g.length g :=
  at_radius g hv h (by decide) (by decide +kernel)
end Circuit.Fringe
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
