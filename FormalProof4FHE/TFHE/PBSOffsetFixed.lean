module
public import FormalProof4FHE.TFHE.PBSEndpointCost
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Offset
open Triple.Dormant Transcript ColumnLaw
variable {n : ℕ} (s : Setup stock) (x : Errors stock) (i : RoundIdx)
  (R : Log n ColumnLaw.Cell → Fin n → Cipher) (S : Finset RoundIdx)
  (U : Columns) (V : ColumnLaw.Draw n)
variable (P : Log n ColumnLaw.Cell → Prop)
open scoped Classical

/-- A signed difference of two counts at fixed requests and fixed
target observations. Both counts include all starting-cell decisions. -/
def contrast (cs : Log n Cipher) (v : Fin n → Vector) (y : Log n ColumnLaw.Cell) :=
  (𝔼 d, flag (meets s x i cs v y (fun j => answer s x i (cs j) d))) -
  (𝔼 a, flag (meets s x i cs v y a))

def selected (D : Log n ColumnLaw.Cell → ℝ) :=
  ∑ y ∈ Finset.univ.filter P, D y

def localSum := selected P fun y =>
  contrast s x i (R y) (fun a => vector s x S U V a (R y a)) y

theorem events (h : Prior R) (hi : i ∉ S) :
    (𝔼 d, flag (P (mixed s x R S (Function.update U i d) V))) -
      (𝔼 z, flag (P (mixed s x R (insert i S) U (Function.update V i z)))) =
      localSum s x i R S U V P := by
  let A := Finset.univ.filter P
  have he {X : Type} [Fintype X] (f : X → Log n ColumnLaw.Cell) :
      (𝔼 x, flag (P (f x))) = ∑ y ∈ A, 𝔼 x, flag (f x = y) :=
    Transcript.expand f P A (fun _ hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩)
      (fun _ hy => (Finset.mem_filter.mp hy).2)
  simp only [after,before s x i R S U V hi]
  rw [he,he,←Finset.sum_sub_distrib]
  have hp := predictable s x R S U V h
  simp only [Transcript.shared_iff _ _ _ hp,Transcript.fresh_iff _ _ hp]
  rfl

theorem average {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (f g : (RoundIdx → X) → (RoundIdx → Y) → ℝ)
    (e : (RoundIdx → X) → (RoundIdx → Y) → ℝ)
    (h : ∀ u v, (𝔼 x, f (Function.update u i x) v) -
      (𝔼 y, g u (Function.update v i y)) = e u v) :
    (𝔼 u, 𝔼 v, f u v) - (𝔼 u, 𝔼 v, g u v) = 𝔼 u, 𝔼 v, e u v := by
  rw [replace_one (fun u => 𝔼 v, f u v) i,← Finset.expect_sub_distrib]
  refine Finset.expect_congr rfl fun u _ => ?_
  rw [replace_one (g u) i,Finset.expect_comm
    (f := fun x v => f (Function.update u i x) v),← Finset.expect_sub_distrib]
  exact Finset.expect_congr rfl fun v _ => h u v
end Circuit.Offset
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
