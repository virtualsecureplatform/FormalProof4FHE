module
public import FormalProof4FHE.TFHE.PBSSparseIssue
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Sparse
open Double Triple.Dormant Transcript
variable (t : Twiddles) (k : Response.Fixed)
variable (f : Hybrid.Registers) (o : Op) (bs : List Op)
local notation "S" => Logged.setup k
local notation "E" => Logged.errors k
local notation "σ" => secret (Prod.fst k)
local notation "R" => Prod.fst (Prod.snd k)
local notation "T" => Prod.snd (Prod.snd k)

theorem read_next (a : Op) (hl : Fiber.linked (o::a::bs).reverse) : Fiber.readsLast a := by
  have hh : Fiber.linked [a,o] := by
    apply Cascade.suffix hl
    exact ⟨bs.reverse,by simp⟩
  exact hh.1.resolve_left (by simp)

theorem update_tail {n : ℕ} (u : Fin (n+1) → Vector) (l : Fin n) (v : Vector) :
    Fin.tail (Function.update u l.succ v) = Function.update (Fin.tail u) l v := by
  funext j
  by_cases h : j = l
  · subst j; simp [Fin.tail]
  simp [Fin.tail,h]

/-- Which mask coordinate is averaged is deterministic. The word,
other operand and desired parity list may depend on all earlier draws. -/
def fed {n : ℕ} (C : (Fin n → Vector) → Fin n → Cipher) (l j : Fin n) :=
  ∀ u, ∃ (reuse : Bool) (p : Z) (a : Cipher), ∀ v,
    C (Function.update u l v) j = query σ t T reuse p R a v ∧
    ∀ i, i < j → C (Function.update u l v) i = C u i

theorem second_read (a : Op) (hl : Fiber.linked (o::a::bs).reverse) :
    fed t k (issued t k f (o::a::bs)) 0 ((0 : Fin (a::bs).length).succ) := by
  intro u
  refine ⟨decide (a.1+a.2=0),Response.lowPhase S E (Hybrid.query f o) 0,
    f (a.1+a.2-1),fun v => ⟨?_,?_⟩⟩
  · rw [tail,head,Function.update_self]
    exact joined t k f o a (read_next o bs a hl) v
  intro i hi
  have he : i = 0 := by
    apply Fin.ext
    change i.val < 1 at hi
    exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
  rw [he,head,head]
end Circuit.Sparse
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
