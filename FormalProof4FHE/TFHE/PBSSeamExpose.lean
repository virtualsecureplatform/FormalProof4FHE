module
public import FormalProof4FHE.TFHE.PBSSeamPivot
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Seam
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
variable {ρ : Type} [Fintype ρ] (v : Exposure.Trace ρ) (a : ℕ)

/-- A sharper comparison for each vertex, with the guard on both sides. -/
def offers {α : Type} [Fintype α] (F : Cell → RingTape → α → Space) :=
  ∀ (R : RingTape) (P : ρ → Space → Prop),
    (∀ z z' x, (∀ j < a, v.get R z j = v.get R z' j) → P z x → P z' x) →
    (𝔼 z, flag (v.ok R z a ∧ P z (v.get R z a))) ≤
      (1/8) * ∑ i, 𝔼 z, 𝔼 u, flag (v.ok R z a ∧ P z (F i R u))

def ready :=
  ∃ (α : Type) (_ : Fintype α) (_ : Nonempty α) (F : Cell → RingTape → α → Space),
    offers v a F ∧ (∀ i, Rectangle.Light (F i)) ∧ ∀ i, Narrow.Quality (F i)

theorem expose (s : Setup stock) (t : Twiddles) (r : RowWords) (R : RingTape)
    (π : Vector → Equiv.Perm ρ) (g : ρ → Vector) (p : ρ → Z)
    (h : ∀ z u, v.ok R (π u z) a → v.ok R z a ∧
      (∀ j < a, v.get R (π u z) j = v.get R z j) ∧
      v.get R (π u z) a = Smooth.sample s t r (Scalar.sample s (p z) (g z+u)).1 R (g z+u))
    (P : ρ → Space → Prop)
    (hp : ∀ z z' x, (∀ j < a, v.get R z j = v.get R z' j) → P z x → P z' x) :
    (𝔼 z, flag (v.ok R z a ∧ P z (v.get R z a))) ≤
      (1/8) * ∑ i, 𝔼 z, 𝔼 u, flag (v.ok R z a ∧ P z (Smooth.sample s t r i R u)) := by
  have ht : (𝔼 z, 𝔼 u, flag (v.ok R (π u z) a ∧ P (π u z) (v.get R (π u z) a))) =
      𝔼 z, flag (v.ok R z a ∧ P z (v.get R z a)) := by
    rw [Finset.expect_comm]
    have ht (u : Vector) : (𝔼 z, flag (v.ok R (π u z) a ∧ P (π u z) (v.get R (π u z) a))) =
        𝔼 z, flag (v.ok R z a ∧ P z (v.get R z a)) :=
      Fintype.expect_equiv (π u) _ _ fun _ => rfl
    simp only [ht,Fintype.expect_const]
  rw [←ht,←Finset.expect_sum_comm,Finset.mul_expect]
  refine Finset.expect_le_expect fun z _ => le_trans ?_
    (compare s (p z) t r R (fun x => v.ok R z a ∧ P z x))
  let Q := fun u => v.ok R z a ∧ P z (Smooth.sample s t r (Scalar.sample s (p z) u).1 R u)
  refine le_trans ?_ (Fintype.expect_equiv (Equiv.addLeft (g z)) (fun u => flag (Q (g z+u)))
    (fun u => flag (Q u)) (fun _ => rfl)).le
  refine Finset.expect_le_expect fun u _ => monoFlag ?_
  intro hu
  obtain ⟨hv,he,hi⟩ := h z u hu.1
  refine ⟨hv,?_⟩
  rw [←hi]
  exact hp _ _ _ he hu.2
end Circuit.Seam
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
