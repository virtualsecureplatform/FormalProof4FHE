module
public import FormalProof4FHE.TFHE.PBSColumnLawUpdate
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.ColumnLaw
open Double Triple.Dormant Transcript
variable {n : ℕ} (s : Setup stock) (x : Errors stock) (i : RoundIdx)
  (R : Log n Cell → Fin n → Cipher) (S : Finset RoundIdx)
  (U : Columns) (V : Draw n)

def meets (cs : Log n Cipher) (v : Fin n → Vector) (y : Log n Cell) (a : Fin n → Z) :=
  ∀ j, see s x i (cs j,v j) (a j) = y j

/-- A single log test. The mask data in `v` can come from any earlier
draws. The i-th entry is overwritten. Both counts now have fixed signed
requests, with no adaptive evaluation inside either average. -/
def covered (cs : Log n Cipher) (y : Log n Cell) (δ : ℝ) :=
  ∀ (i : RoundIdx) (v : Fin n → Vector),
    (𝔼 a, flag (meets s x i cs v y a)) ≤
      (𝔼 d, flag (meets s x i cs v y (fun j => answer s x i (cs j) d))) + δ

variable (P : Log n Cell → Prop) {δ : ℝ}

theorem cross (h : Prior R) (hi : i ∉ S) (hδ : 0 ≤ δ)
    (hp : ∀ y, P y → covered s x (R y) y δ) :
    (𝔼 z, flag (P (mixed s x R (insert i S) U (Function.update V i z)))) ≤
    (𝔼 d, flag (P (mixed s x R S (Function.update U i d) V))) + 4096^n * δ := by
  have ht : ∀ y, P y → (𝔼 z, flag (box (info s x R S U V) (see s x i) y z)) ≤
      (𝔼 d, flag (box (info s x R S U V) (see s x i) y
        (fun a => answer s x i (info s x R S U V y a).1 d))) + δ :=
    fun y hy => hp y hy i (fun a => vector s x S U V a (R y a))
  have hh := Transcript.charge (info s x R S U V) (see s x i)
    (fun _ q => answer s x i q.1) (predictable s x R S U V h)
    (tag s x i) (tag_eq s x i) P hδ ht
  have hc : (Fintype.card (SliceCell.Bin × Bool) : ℝ) = 4096 := by
    simp [Fintype.card_prod,SliceCell.Bin]
  rw [hc] at hh
  simp only [after,before s x i R S U V hi]
  exact hh
end Circuit.ColumnLaw
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
