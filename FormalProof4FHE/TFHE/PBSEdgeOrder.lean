module
public import FormalProof4FHE.TFHE.PBSEdgePair
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Edge
open Triple.Dormant Double Fiber
def movesOne (z : Cipher × Cipher) (d : Direction) :=
  (coeff z.1 d = 1 ∧ coeff z.2 d = 0) ∨ (coeff z.2 d = 1 ∧ coeff z.1 d = 0)

open Classical in
def select (z : Cipher × Cipher) : Direction :=
  if h : ∃ d, movesOne z d then h.choose else 0

theorem selected (z : Cipher × Cipher) (h : Coincide.either z.1 z.2) :
    movesOne z (select z) := by
  have hh : ∃ d, movesOne z d := by
    rcases h with ⟨d,hd⟩|⟨d,hd⟩
    · exact ⟨d,Or.inl hd⟩
    exact ⟨d,Or.inr hd⟩
  unfold select
  rw [dite_eq_left hh]
  exact hh.choose_spec

variable (t : Twiddles) (b : Fin 1 → Bool) (k : Table) (n : Noise)

def vary (v : Vector) (p : Step) :=
  moveAt b k n (select (requests t b k n p)) v p

theorem permute (v : Vector) : Function.Bijective (vary t b k n v) := by
  apply Finite.injective_iff_bijective.mp
  intro p q h
  unfold vary at h
  have he := congrArg (requests t b k n) h
  rw [fixed_req,fixed_req] at he
  rw [he] at h
  exact move_inj b k n _ v h

def shuffle (v : Vector) : Equiv.Perm Step :=
  Equiv.ofBijective _ (permute t b k n v)
end Circuit.Edge
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
