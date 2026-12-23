module
public import FormalProof4FHE.TFHE.PBSRootedSlice
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Rooted
open Double Triple.Dormant
open Chronology (graph number edge clean)
open Cone (Slice rename includeGate demand slice)
variable (n : ℕ) (os : List Op)

variable (a : ℕ)

def above (s : Finset Op) (a : ℕ) := s.filter fun p => a < p.1

def later (a k : ℕ) := Finset.Ico (max (n+1) (a+1)) (n+1+k)

theorem produced :
    ((graph n os).toFinset.filter fun p => a ≤ p.1).card ≤ (later n a os.length).card := by
  simp only [later,Nat.card_Ico]
  induction os with
  | nil => simp [graph]
  | cons o ps ih =>
    rw [graph,List.toFinset_cons,Finset.filter_insert,List.length_cons]
    split
    next h =>
      have hk := (Chronology.edge_ok n ps.length o).2
      exact (Finset.card_insert_le _ _).trans (by omega)
    omega

theorem used (r : Slice) (js : List ℕ) (h : covers n r js) :
    (later n a r.code.length).card ≤ js.length +
      2*(above (graph n r.code).toFinset a).card := by
  let v := above (graph n r.code).toFinset a
  have hs : later n a r.code.length ⊆
      (js.toFinset.image (address n r)) ∪ (v.image Prod.fst ∪ v.image Prod.snd) := by
    intro u hu
    obtain ⟨hl,hr⟩ := Finset.mem_Ico.mp hu
    have hm := max_le_iff.mp hl
    rcases h u hm.1 hr with ⟨j,hj,he⟩|⟨p,hp,he⟩
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_,List.mem_toFinset.mpr hj,he⟩)
    have ht := (Chronology.graph_ok n r.code p hp).1
    have hv : p ∈ v := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hp,by omega⟩
    exact Finset.mem_union_right _ (Finset.mem_union.mpr
      (he.imp (fun he => Finset.mem_image.mpr ⟨_,hv,he⟩) (fun he => Finset.mem_image.mpr ⟨_,hv,he⟩)))
  refine (Finset.card_le_card hs).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add
    (Finset.card_image_le.trans (List.toFinset_card_le _)) ?_))
  rw [two_mul]
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
end Circuit.Rooted
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
