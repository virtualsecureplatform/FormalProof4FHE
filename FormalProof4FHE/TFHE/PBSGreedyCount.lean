module
public import FormalProof4FHE.TFHE.PBSGreedyPivots
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Greedy
open Double Triple.Dormant Transcript Harmonic
open scoped Classical
variable {n : ℕ} (cs : Fin n → Cipher) (j : Fin n)
set_option exponentiation.threshold 18000

variable (I : Finset (Fin n)) (m : ℕ)

theorem bound (A : Finset (Tuple n)) (ha : A ⊆ Harmonic.residual (requests cs))
    {r : ℕ} (c : Z → Fin r)
    (hc : ∀ k ∈ A, ∀ l ∈ A, ∀ i, c (k i) = c (l i) → k i = l i) :
    A.card ≤ r ^ gaps cs := by
  let g : ↥A → ↥((picked cs n)ᶜ : Finset (Fin n)) → Fin r := fun z i => c (z.val i.val)
  have hg : Function.Injective g := by
    intro x y he
    apply Subtype.ext
    exact same cs n x.val y.val (ha x.property) (ha y.property) le_rfl fun i hi =>
      hc _ x.property _ y.property _ (congrFun he ⟨i,Finset.mem_compl.mpr hi⟩)
  simpa only [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin,outside] using
    Fintype.card_le_of_injective g hg

theorem total : (Harmonic.residual (requests cs)).card ≤ 65536 ^ gaps cs :=
  bound cs _ (Finset.Subset.refl _) id (fun _ _ _ _ _ h => h)

theorem grid (d : ℕ) : ((Harmonic.residual (requests cs)).filter (Quarter.grid d)).card ≤
    2^(d*gaps cs) := by
  rw [pow_mul]
  refine bound cs _ (Finset.filter_subset _ _) (Quarter.index d) ?_
  exact fun u hu v hv j => Quarter.recover d _ _
    ((Finset.mem_filter.mp hu).2 j) ((Finset.mem_filter.mp hv).2 j)
end Circuit.Greedy
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
