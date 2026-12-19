module
public import FormalProof4FHE.TFHE.PBSRectangleInput
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Exposure
open Double Triple.Dormant Fiber Smooth Rectangle
set_option exponentiation.threshold 4096
/-- Suffix masks in chronological order. The guard records the
successful prefix through a given vertex in the real execution. -/
structure Trace (ρ : Type) where
  get : RingTape → ρ → ℕ → Space
  ok : RingTape → ρ → ℕ → Prop
  earlier : ∀ R z a b, b < a → ok R z a → ok R z b

abbrev Cell := Fin 2048
variable {ρ α : Type} [Fintype ρ] [Fintype α]
variable (v : Trace ρ) (a : ℕ) (F : Cell → RingTape → α → Space)

/-- Comparison for observables depending only on strictly earlier
vertices. The original guard is kept on both sides. -/
def Supplies :=
  (∀ i, Light (F i)) ∧
  ∀ (R : RingTape) (P : ρ → Space → Prop),
    (∀ z z' x, (∀ j < a, v.get R z j = v.get R z' j) → P z x → P z' x) →
    (𝔼 z, flag (v.ok R z a ∧ P z (v.get R z a))) ≤
      ∑ i, 𝔼 z, 𝔼 u, flag (v.ok R z a ∧ P z (F i R u))

def Available :=
  ∃ (β : Type) (_ : Fintype β) (_ : Nonempty β) (G : Cell → RingTape → β → Space),
    Supplies v a G

theorem charge (hf : Supplies v a F) (P : RingTape → ρ → Space → Prop)
    (hp : ∀ R z z' x, (∀ j < a, v.get R z j = v.get R z' j) → P R z x → P R z' x)
    (h : ∀ i, (𝔼 R, 𝔼 z, 𝔼 u, flag (v.ok R z a ∧ P R z (F i R u))) ≤ 1/2^310) :
    (𝔼 R, 𝔼 z, flag (v.ok R z a ∧ P R z (v.get R z a))) ≤ 1/2^299 := by
  refine (Finset.expect_le_expect fun R _ => hf.2 R (P R) (hp R)).trans ?_
  rw [Finset.expect_sum_comm]
  refine (Finset.sum_le_sum fun i _ => h i).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num
end Circuit.Exposure
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
