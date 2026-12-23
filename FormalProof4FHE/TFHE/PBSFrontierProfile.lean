module
public import FormalProof4FHE.TFHE.PBSOccupancyCertificate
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

variable (s : Finset Op) (a : ℕ)

/-- Count all pairs up to and including this latest operand. -/
def through := (s.filter fun x => x.1 ≤ a).card

/-- Only repeated latest operands constrain the graph profile. -/
def fits (k b : ℕ) :=
  ∀ x ∈ s, 2 ≤ (high s x.1).card →
    through s x.1 ≤ k ∨ through s x.1 + (high s x.1).card ≤ b

instance test : Decidable (fits s k b) := by unfold fits;infer_instance

theorem monotone {k' b' : ℕ} (h : fits s k b) (hk : k ≤ k') (hb : b ≤ b') :
    fits s k' b' := by
  intro x hx hd
  exact (h x hx hd).imp (fun hs => hs.trans hk) fun hs => hs.trans hb

theorem covered (h : fits s k b) (hk : k ≤ K) (hb : b ≤ K+2) :
    Balanced.covered s k K b := by
  intro v hv a' hl hd
  have ht : v ⊆ s.filter fun x => x.1 ≤ a' :=
    fun x hx => Finset.mem_filter.mpr ⟨hv hx,hl x hx⟩
  have hw : v.card ≤ through s a' := Finset.card_le_card ht
  have hu : (high v a').card ≤ (high s a').card :=
    Finset.card_le_card (Finset.filter_subset_filter _ hv)
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < (high v a').card by omega)
  obtain ⟨hm,rfl⟩ := Finset.mem_filter.mp hx
  rcases h x (hv hm) (hd.trans hu) with h'|h'
  · exact ⟨hw.trans (h'.trans hk),Or.inl (hw.trans h')⟩
  exact ⟨by omega,Or.inr (by omega)⟩

theorem tapered (h : Leaf.tapered s k) : fits s k b := by
  intro x hx hd
  obtain ⟨y,hy,he⟩ := Finset.exists_mem_ne (show 1 < (high s x.1).card from hd) x
  have hm := Finset.mem_filter.mp hy
  exact Or.inl ((h x hx y hm.1 hm.2.symm).resolve_left (Ne.symm he))

theorem regular (h : FanIn.regular s b) : fits s k b :=
  fun x hx _ => Or.inr (h x.1 ⟨x,Finset.mem_filter.mpr ⟨hx,rfl⟩⟩)

theorem budget (h : fits s k b) (hk : 1 ≤ k) (hw : k ≤ K) (hb : b ≤ K+2)
    (hc : DoubleView.fits k e m) (he : b+4*e ≤ 2472) (ho : orderedEdges s)
    (hn : s.card ≤ 5517) :
    Leaf.budget s (K*(1/2^e) + Leaf.balance s.card) := by
  intro ρ _ _ v hv
  exact (Balanced.total s hk hw hc he ho (covered s h hw hb) hn v hv).trans
    (Balanced.last le_rfl)
end Circuit.Frontier
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
