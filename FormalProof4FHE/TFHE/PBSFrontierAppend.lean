module
public import FormalProof4FHE.TFHE.PBSFrontierTight
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Frontier
open Double Triple.Dormant Fiber Exposure Expansion Expansion.Term
open Grouped (high)
open Chronology (graph)
variable {n : ℕ} (bits : Fin (n+1) → Bool) (t : Twiddles) (d : ℕ)
variable (rows : RowLaws stock) (os : List Op) (o : Op)
variable {p q k K b e m u g : ℕ}
local notation "G" => List.toFinset (graph n os)
local notation "P" => stockLaw rows (n+1)
local notation "F" => fun l => Measure.real P (Set.ofPred (Tilt.failure bits t d l))
local notation "C" => Cone.Slice.code (Cone.slice n (o::os) [0])
local notation "T" => expr n (o::os) 0

section
variable (s : Finset Op) (x : Op) (hx : ∀ y ∈ s, y.1 < x.1)

include hx in
theorem insert (h : fits s k b) : fits (Insert.insert x s) k b := by
  intro y hy hd
  rcases Finset.mem_insert.mp hy with rfl|hy
  · have hi : high (Insert.insert y s) y.1 ⊆ {y} := by
      intro p hp
      obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hp
      rcases Finset.mem_insert.mp ha with hp|hp
      · exact Finset.mem_singleton.mpr hp
      exact (Nat.ne_of_lt (hx p hp) hb).elim
    have hh := hd.trans (Finset.card_le_card hi)
    simp at hh
  have hu := hx y hy
  have he : high (Insert.insert x s) y.1 = high s y.1 := by
    simp only [high,Finset.filter_insert,(Nat.ne_of_lt hu).symm,ite_false]
  have ht : through (Insert.insert x s) y.1 = through s y.1 := by
    simp only [through,Finset.filter_insert,not_le.mpr hu,ite_false]
  rw [he] at hd
  rw [ht,he]
  exact h _ hy hd

end

def continues : List Op → Prop
  | [] => True
  | a::l => readsLast a ∧ continues l

theorem after (hl : readsLast o) (n : ℕ) :
    ∀ y ∈ graph n os, y.1 < (Chronology.edge n os.length o).1 := by
  intro y hy
  have hh := (Chronology.graph_ok n os y hy).2
  cases os with
  | nil => simp [graph] at hy
  | cons z l =>
    have hl' : Chronology.number n (l.length+1) o.1 = n+1+l.length ∨
        Chronology.number n (l.length+1) o.2 = n+1+l.length := by
      rcases hl with h|h
      · left; rw [h,Chronology.number]
      right;rw [h,Chronology.number]
    rw [List.length_cons] at hh ⊢
    simp only [Chronology.edge,ordered]
    split <;> simp only [Prod.fst_swap] <;> omega

theorem extend {ps : List Op} (hc : continues ps) (hh : (graph n os).Nodup)
    (hf : fits G k b) :
    (graph n (ps++os)).Nodup ∧ fits (graph n (ps++os)).toFinset k b := by
  induction ps with
  | nil => exact ⟨hh,hf⟩
  | cons a ps ih =>
    obtain ⟨h,h'⟩ := ih hc.2
    have he := after (ps++os) a hc.1 n
    rw [List.cons_append,graph,List.nodup_cons,List.toFinset_cons]
    exact ⟨⟨fun ha => lt_irrefl _ (he _ ha),h⟩,
      insert _ _ (fun y hy => he y (List.mem_toFinset.mp hy)) h'⟩

theorem small (h : os.length ≤ k) : fits G k b := by
  intro x _ _
  exact Or.inl ((Finset.card_le_card (Finset.filter_subset _ _)).trans
    ((List.toFinset_card_le _).trans ((Chronology.graph_length n os).trans_le h)))
end Circuit.Frontier
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
