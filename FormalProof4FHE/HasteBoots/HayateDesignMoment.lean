module
public import FormalProof4FHE.HasteBoots.HayateDesignRandom

@[expose] public section
/-! Group the unnormalised moment by loss profile as in Lemma 4.4. -/
namespace FormalProof4FHE.HasteBoots.HayateDesign
open Finset Module
open scoped Classical
noncomputable section

variable {F V J I : Type} [Field F] [Fintype F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] [Fintype V] [Fintype I]


variable (p : I → V →ₗ[F] F) (L : I → V →ₗ[F] (J → F))

def profile (U : Submodule F V) (i : I) := loss (p i) (L i) U

/-- Integer form of the geometric subspace estimate (Lemma 4.3).
It suffices to count exact profiles instead of all dominating profiles. -/
def incidence (r C : ℕ) :=
  ∀ s : I → ℕ, ((spaces F V r).filter fun U => profile p L U = s).card *
    Fintype.card F ^ (∑ i, s i) ≤ C

theorem group_loss {r C : ℕ} (bound : incidence p L r C) :
    moment p L r ≤ (r+1)^Fintype.card I * C := by
  let S := Fintype.piFinset fun _ : I => range (r+1)
  have into : ∀ U ∈ spaces F V r, profile p L U ∈ S := by
    intro U hU
    apply Fintype.mem_piFinset.mpr
    intro i
    rw [mem_range,← (mem_filter.mp hU).2]
    exact Nat.lt_succ_of_le (Submodule.finrank_mono inf_le_left)
  have size : S.card = (r+1)^Fintype.card I := by
    simp [S,Fintype.card_piFinset]
  unfold moment
  rw [← sum_fiberwise_of_maps_to into,← size,← smul_eq_mul,← sum_const]
  refine sum_le_sum fun s _ => le_trans ?_ (bound s)
  rw [← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro U hU
  have eq : totalLoss p L U = ∑ i, s i := by
    change (∑ i, profile p L U i) = _
    rw [(mem_filter.mp hU).2]
  rw [eq]

end
end FormalProof4FHE.HasteBoots.HayateDesign
