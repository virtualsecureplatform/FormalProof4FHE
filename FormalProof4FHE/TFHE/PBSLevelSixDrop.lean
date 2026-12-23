module
public import FormalProof4FHE.TFHE.PBSLevelSixFrequent
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.LevelSix
open Double Triple.Dormant Transcript Harmonic
open scoped Classical
open MixedCount (C point useful count pool odd)
open TwoWeights (tuned)
open Letters (places)
variable {n : ℕ}
set_option exponentiation.threshold 26000
variable (q : Tuple n) (a : C) (v : Fin n → C)
variable (cs : Fin n → Cipher)

def lower (b : C) : Rotor.C := ⟨b.val % 32,by omega⟩
def twice (q : Tuple n) : Tuple n := fun j => 2*q j

theorem times (b : C) : 2*point (a*b) = Rotor.point (lower a * lower b) :=
  (by decide +kernel : ∀ a b : C, 2*point (a*b) = Rotor.point (lower a * lower b)) a b

theorem reduce (b : C) : 2*point b = Rotor.point (lower b) :=
  (by decide +kernel : ∀ b : C, 2*point b = Rotor.point (lower b)) b

theorem parity (ha : odd a) : Rotor.odd (lower a) := by
  unfold Rotor.odd lower
  unfold MixedCount.odd at ha
  simp only
  omega

theorem copies (b : C) :
    (places q (point b)).card ≤ (places (twice q) (Rotor.point (lower b))).card := by
  refine Finset.card_le_card fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  rw [twice,(Finset.mem_filter.mp hi).2,reduce]

theorem doubled (hq : q ∈ Harmonic.residual (requests cs)) (hg : Quarter.grid 6 q)
    (hu : ¬ Quarter.grid 5 q) : twice q ∈ Harmonic.residual (requests cs) := by
  apply (Harmonic.mem _ _).mpr
  refine ⟨?_,fun d => ?_⟩
  · intro he
    refine hu fun j => ?_
    have hx : 2*q j = 0 := congrFun he j
    rw [←reconstruct (q j) (hg j)] at hx ⊢
    exact (by decide +kernel : ∀ b : C, 2*point b = 0 → 2^(16-5) ∣ (point b).val) _ hx
  have hh := ((Harmonic.mem _ _).mp hq).2 d
  simpa only [Harmonic.dot,twice,Finset.mul_sum,←mul_assoc,mul_zero] using
    congrArg (fun a : Z => (2:Z)*a) hh
end Circuit.LevelSix
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
