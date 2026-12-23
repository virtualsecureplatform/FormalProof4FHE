module
public import FormalProof4FHE.TFHE.PBSEdgeTied
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Edge
open Triple.Dormant Double Fiber
abbrev Step := SwitchMasks × MasksIn 1 × MasksIn 1
abbrev Noise := RowWords × (Fin 1 → Word) × (Fin 1 → Word)
abbrev Table := Secret × RingTape

def join (k : Table) (n : Noise) (p : Step) : Runs :=
  ((k.1,k.2,p.1,n.1),(p.2.1,n.2.1),(p.2.2,n.2.2))

variable (t : Twiddles) (b : Fin 1 → Bool) (k : Table)

def translate (e : Fin 1 → Word) (d : Direction) (v : Vector) (m : MasksIn 1) : MasksIn 1 :=
  fun i => (Triple.adjust (withRing (secret k.1) k.2) ⟨(m i).2,Shared.Circuit.source b 0,e i,none⟩ d v (m i).1,(m i).2)

theorem injective (e : Fin 1 → Word) (d : Direction) (v : Vector) :
    Function.Injective (translate b k e d v) := by
  intro x y h
  funext i
  have he := congrFun h i
  simp only [translate,Prod.mk.injEq] at he
  refine Prod.ext ?_ he.2
  have hh := he.1
  rw [he.2] at hh
  exact Equiv.injective _ hh

theorem simplified (r : RowWords) (e : Fin 1 → Word) (m : MasksIn 1) (W : SwitchMasks) :
    branch t b (k.1,k.2,W,r) (m,e) =
    Triple.out (withRing (secret k.1) k.2) ⟨(m 0).2,Shared.Circuit.source b 0,e 0,none⟩
      (m 0).1 t r W :=
  child t b _ _

theorem left_shift (e : Fin 1 → Word) (d : Direction) (v : Vector) (m : MasksIn 1) :
    (translate b k e d v m 0).1 = Triple.adjust (withRing (secret k.1) k.2)
      ⟨(m 0).2,Shared.Circuit.source b 0,e 0,none⟩ d v (m 0).1 := rfl

theorem pair_shift (e : Fin 1 → Word) (d : Direction) (v : Vector) (m : MasksIn 1) :
    translate b k e d v m 0 = (Triple.adjust (withRing (secret k.1) k.2)
      ⟨(m 0).2,Shared.Circuit.source b 0,e 0,none⟩ d v (m 0).1, (m 0).2) := rfl

theorem right_shift (e : Fin 1 → Word) (d : Direction) (v : Vector) (m : MasksIn 1) :
    (translate b k e d v m 0).2 = (m 0).2 := by
  rw [pair_shift]

theorem fixed_branch (r : RowWords) (e : Fin 1 → Word) (d : Direction) (v : Vector)
    (m : MasksIn 1) (W : SwitchMasks) :
    branch t b (k.1,k.2,W + move d v,r) (translate b k e d v m,e) =
      branch t b (k.1,k.2,W,r) (m,e) := by
  rw [simplified,simplified]
  rw [left_shift,right_shift,Triple.invariant]

theorem holds (r : RowWords) (e : Fin 1 → Word) (d : Direction) (v : Vector)
    (m : MasksIn 1) (W : SwitchMasks) :
    next t b (k.1,k.2,W + move d v,r) (translate b k e d v m,e) =
      next t b (k.1,k.2,W,r) (m,e) := by
  unfold next
  rw [fixed_branch]
end Circuit.Edge
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
