module
public import FormalProof4FHE.TFHE.PBSPaddedSupply
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Padded
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
variable {m : ℕ} {ρ : Type} [Fintype ρ] [Nonempty ρ]
variable {α : Fin m → Type} [∀ j, Fintype (α j)] [∀ j, Nonempty (α j)]
variable (v : Exposure.Trace ρ) (F : (j : Fin m) → Exposure.Cell → RingTape → α j → Space)
variable (j : Fin m) (R : RingTape)


variable (s : Finset Op)

def witnessed (z : ρ) :=
  ∃ u ⊆ s, u.Nonempty ∧ (∀ p ∈ u, v.ok R z p.1) ∧ edgesum u (v.get R z) = 0

omit [Fintype ρ] [Nonempty ρ] [∀ j, Fintype (α j)] [∀ j, Nonempty (α j)] in
theorem include_witness (hs : orderedEdges s) (hl : ∀ p ∈ s, p.1 < m) (x : Extra α) (z : ρ)
    (h : witnessed v R s z) : Grouped.event (fill v F) s R (x,z) := by
  obtain ⟨u,hu,hn,ha,he⟩ := h
  refine ⟨fun _ _ => trivial,u,hu,hn,Eq.trans ?_ he⟩
  apply Finset.sum_congr rfl
  intro e hh
  have hm := hl _ (hu hh)
  have hg := ha e hh
  have hp := hs e (hu hh)
  have hv : v.ok R z e.2 := (lt_or_eq_of_le hp).elim
    (fun h => v.earlier _ _ _ _ h hg) (fun h => h.symm ▸ hg)
  rw [real v F ⟨_,hm⟩ R x z hg,real v F ⟨_,hp.trans_lt hm⟩ R x z hv]

def budget (b : ℝ) :=
  ∀ {σ : Type} [Fintype σ] [Nonempty σ] (w : Exposure.Trace σ),
    Grouped.ready w s → Grouped.cost w s ≤ b

/-- The price for one event on the completed graph covers the union
of all first losses, with no factor for the number of prefixes. -/
theorem transfer (hs : orderedEdges s) (hl : ∀ p ∈ s, p.1 < m)
    (h : ∀ i < m, Exposure.Available v i) {b : ℝ} (hc : budget s b) :
    (𝔼 S, 𝔼 z, flag (witnessed v S s z)) ≤ b := by
  choose β hf hn G hg using fun i : Fin m => h i i.isLt
  let _ : ∀ i, Fintype (β i) := hf
  let _ : ∀ i, Nonempty (β i) := hn
  have ha (i : Fin m) : Exposure.Available (fill v G) i :=
    ⟨β i,hf i,hn i,G i,all v G i (hg i)⟩
  have hw : Grouped.ready (fill v G) s := fun e he =>
    ⟨ha ⟨_,hl _ he⟩,ha ⟨_,(hs e he).trans_lt (hl _ he)⟩⟩
  refine le_trans ?_ (hc (fill v G) hw)
  apply Finset.expect_le_expect
  intro S _
  rw [←Finset.univ_product_univ,Finset.expect_product]
  apply Finset.le_expect Finset.univ_nonempty
  intro x _
  exact Finset.expect_le_expect fun z _ => monoFlag (include_witness v G S s hs hl x z)
end Circuit.Padded
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
