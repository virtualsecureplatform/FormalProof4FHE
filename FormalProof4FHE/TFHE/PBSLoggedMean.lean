module
public import FormalProof4FHE.TFHE.PBSLoggedActual
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Logged
open Triple.Dormant Hybrid Transcript
variable (t : Twiddles) (d : ℕ) (k : Response.Fixed)
variable (v : Bits) (f : Registers) (o : Op)
local notation "S" => setup k
local notation "E" => errors k

variable (p : Registers → ℝ)

theorem expected :
    (𝔼 u, flag (acceptsFrame t d k v f o (ColumnLaw.observe S E (Hybrid.query f o) u)) *
      p (advance t k f (ColumnLaw.observe S E (Hybrid.query f o) u))) =
      Hybrid.advance t d k v f o p := by
  by_cases hc : active (Hybrid.query f o)
  · have hh := Response.conditional S E (Hybrid.query f o) hc
      (fun u _ => flag (acceptsFrame t d k v f o (ColumnLaw.observe S E (Hybrid.query f o) u)) *
        p (advance t k f (ColumnLaw.observe S E (Hybrid.query f o) u)))
    simp only [Fintype.expect_const,accepts_actual,actual] at hh
    exact hh.symm
  simp [acceptsFrame,hc,Hybrid.advance,Hybrid.keep,Hybrid.accepts]

theorem append (os : List Op) :
    Hybrid.weight t d k v f (os ++ [o]) p =
      Hybrid.advance t d k v f o (fun g => Hybrid.weight t d k (Hybrid.update v o) g os p) := by
  induction os generalizing p with
  | nil => rfl
  | cons a os ih =>
    rw [List.cons_append,Hybrid.weight,Hybrid.bit_append,ih]
    rfl

theorem cons_mean {m : ℕ} (g : (Fin (m+1) → Vector) → ℝ) :
    (𝔼 us, g us) = 𝔼 u, 𝔼 z : Fin m → Vector, g (Fin.cons u z) := by
  let e := Fin.consEquiv (fun _ : Fin (m+1) => Vector)
  rw [← Fintype.expect_equiv e (fun z => g (e z)) g (fun _ => rfl),
    ←Finset.univ_product_univ,Finset.expect_product]
  rfl

theorem fresh_step (bs : List Op) (u : Vector) (z : Fin bs.length → Vector) :
    safe t d k v f (o::bs) (sample t k f (o::bs) (Fin.cons u z)) ↔
      let y := ColumnLaw.observe S E (Hybrid.query f o) u
      acceptsFrame t d k v f o y ∧ safe t d k (Hybrid.update v o)
        (advance t k f y) bs (sample t k (advance t k f y) bs z) := by
  let us : Fin (o::bs).length → Vector := Fin.cons u z
  have h := split t d k v f o bs (fun i _ => us i)
  exact h
end Circuit.Logged
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
