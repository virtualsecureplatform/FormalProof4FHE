module
public import FormalProof4FHE.TFHE.PBSPriorityStock
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Priority
open Double Triple.Dormant Fiber
variable {n : ℕ} (k : ℕ) (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)
local notation "μ" => stockLaw rows (n+1)
local notation "I" => Signed.interrupted bits t

def problem (os : List Op) (v : Batch (n+1)) := I os v ∨ shortage k bits t os v

theorem continues (os : List Op) (p o : Op) (v : Batch (n+1))
    (h : problem k bits t (o::p::os) v) :
    problem k bits t (p::os) v ∨ late k bits t os p o v := by
  apply or_iff_not_imp_left.mpr
  intro h₀
  have hc : Signed.clear t (secret v.1) (Circuit.inputs bits v.1 v.2.1) v.2.2 (p::os) :=
    Classical.byContradiction (fun h => h₀ (Or.inl h))
  have hk : k ≤ height (prior (secret v.1) t (Circuit.inputs bits v.1 v.2.1) v.2.2 (p::os)) :=
    le_of_not_gt (fun h => h₀ (Or.inr ⟨hc,h⟩))
  rcases h with h|h
  · refine ⟨hc.1,hk,?_,fun hh => h ⟨hh,hc⟩⟩
    rw [prior_length,List.length_cons]
  exact absurd h.2 (not_lt.mpr (hk.trans (grow _ _)))

theorem boundary (os : List Op) (hl : Fiber.linked os) (hm : k+2 ≤ os.length) (hu : os.length ≤ 5517) :
    (μ).real (Set.ofPred (problem k bits t os)) ≤ AngleCount.reserve os.length + charge k os.length :=
  (measureReal_union_le _ _).trans (add_le_add (AngleCount.interrupted_bound bits rows t os hl hu)
    (shortage_bound k bits rows t os hl hm))

theorem step (hk : k ≤ 2758) (os : List Op) (p o : Op) (h : readsLast o) :
    (μ).real (Set.ofPred (problem k bits t (o::p::os))) ≤
      (μ).real (Set.ofPred (problem k bits t (p::os))) + toll k (os.length+1) :=
  (measureReal_mono (fun v hv => continues k bits t os p o v hv)).trans
    ((measureReal_union_le _ _).trans (add_le_add le_rfl (late_bound k bits rows t hk os p o h)))
end Circuit.Priority
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
