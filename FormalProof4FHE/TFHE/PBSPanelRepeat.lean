module
public import FormalProof4FHE.TFHE.PBSPanelFirst
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Panel
open Triple.Dormant Nibble
variable (rows : RowLaws stock) (t : Twiddles) (d : ℕ)
variable {n : ℕ} (bits : Fin (n+1) → Bool) (os : List Op) (o : Op)
variable (A : Book → Prop)

/-- The larger exponent is available at every repeated operand,
including two reads of the same earlier bootstrap. -/
theorem repeated {p q r : ℕ} (H : Hybrid.Budget d p q) (hr : r ≤ q)
    {j m : ℕ} (P : Fin m → ℕ)
    (hp : ∀ b, A b → Pinned.passes os (j,j) P b)
    (hc : Pinned.cost (Fin m) = 2^(q-r)) :
    (stockLaw rows (n+1)).real (Set.ofPred (firstMiss t d bits os (j,j) A)) ≤ 1/2^r := by
  refine (first_miss rows t d bits os (j,j) A H.low).trans ?_
  have h := Pinned.portion_le t d bits rows os (j,j) hp
  have hm := Pinned.named t d bits rows os (j,j) P H.low
  unfold Pinned.accounted at hm
  rw [hc] at hm
  refine le_trans (add_le_add le_rfl (h.trans hm)) ?_
  refine Occupancy.amplify r hr (by unfold Hybrid.initial;positivity) ?_
  have he := H.enough t bits rows os (j,j)
  rw [ite_eq_right (fun h => h.2 rfl)] at he
  exact he

def missed (b : Bits) (a : Batch 28) :=
  Tilt.failure b t d (again::earlier) a ∧ ¬Tilt.failure b t d earlier a ∧
    event t b a

theorem on_history (b : Bits) {p q r : ℕ}
    (H : Hybrid.Budget d p q) (hr : r ≤ q) (he : q-r = 44) :
    (stockLaw rows 28).real (Set.ofPred (missed t d b)) ≤ 1/2^r := by
  have hc : Pinned.cost (Fin 4) = 2^(q-r) := by rw [he];norm_num [Pinned.cost]
  exact repeated rows t d (n := 27) b earlier separate H hr locations
    (j := 27) (fun _ h => h.1) hc

theorem at42 (b : Bits) :
    (stockLaw rows 28).real (Set.ofPred (missed t 42 b)) ≤ 1/2^149 :=
  on_history rows t 42 b Hybrid.budget42 (by decide) (by decide)

theorem at44 (b : Bits) :
    (stockLaw rows 28).real (Set.ofPred (missed t 44 b)) ≤ 1/2^151 :=
  on_history rows t 44 b Hybrid.budget44 (by decide) (by decide)

theorem at48 (b : Bits) :
    (stockLaw rows 28).real (Set.ofPred (missed t 48 b)) ≤ 1/2^115 :=
  on_history rows t 48 b Hybrid.budget48 (by decide) (by decide)
end Circuit.Panel
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
