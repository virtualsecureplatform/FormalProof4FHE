module
public import FormalProof4FHE.TFHE.PBSParityWalkUnion
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.ParityWalk
open Double Triple.Dormant Transcript Harmonic
open scoped Classical
variable {n : ℕ} (cs : Fin n → Cipher) (k : Tuple n) (I : Finset (Fin n))
set_option exponentiation.threshold 18000

def pattern : Tuple n := fun i => if i ∈ I then HalfWave.half else 0

theorem support : Sparse.supp (pattern I) = I := by
  ext j
  by_cases h : j ∈ I <;> simp [Sparse.supp,pattern,h,HalfWave.nonzero]

theorem many : repeated (pattern I) ↔ 11 ≤ I.card := by
  have he : Letters.places (pattern I) HalfWave.half = I := by
    ext j
    by_cases h : j ∈ I <;> simp [Letters.places,pattern,h,Ne.symm HalfWave.nonzero]
  rw [repeated,he]

theorem scale (h : k ∈ Harmonic.residual (requests cs)) (hi : I.Nonempty)
    (v : Z) (hv : ∀ i, v*k i = pattern I i) :
    pattern I ∈ Harmonic.residual (requests cs) := by
  apply (Harmonic.mem _ _).mpr
  constructor
  · obtain ⟨i,hi⟩ := hi
    intro he
    have hu := congrFun he i
    exact HalfWave.nonzero (by simpa only [pattern,ite_eq_left hi,Pi.zero_apply] using hu)
  intro d
  have hd := ((Harmonic.mem _ _).mp h).2 d
  simpa only [Harmonic.dot,Finset.mul_sum,←mul_assoc,hv,mul_zero] using
    congrArg (fun a => v*a) hd

theorem reduce (h : k ∈ Harmonic.residual (requests cs)) :
    ∃ I ⊆ Sparse.supp k, I.Nonempty ∧ pattern I ∈ Harmonic.residual (requests cs) := by
  obtain ⟨v,I,hi,hs,hv⟩ := Sparse.mask_bits k ((Harmonic.mem _ _).mp h).1
  exact ⟨I,hs,hi,scale cs k I h hi v hv⟩
end Circuit.ParityWalk
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
