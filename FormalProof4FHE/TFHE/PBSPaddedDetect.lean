module
public import FormalProof4FHE.TFHE.PBSPaddedGraph
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Padded
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
open Chronology (graph edge)
variable {n : ℕ} (bits : Fin (n+1) → Bool) (k : Secret) (t : Twiddles)
  (e : Fin (n+1) → Word) (r : RowWords)
variable (os : List Op) (o : Op)
local notation "v" => Chronology.trace bits k t e r
local notation "G" => List.toFinset (Chronology.graph n os)

theorem lift (R : RingTape) (z : Chronology.Masks n) (u : Finset Op)
    (h : u ⊆ (graph n (o::os)).toFinset)
    (hn : u.Nonempty) (ha : ∀ p ∈ u, (v os).ok R z p.1)
    (he : edgesum u ((v os).get R z) = 0) :
    witnessed (v (o::os)) R (graph n (o::os)).toFinset z := by
  have hg (p : Op) (hp : p ∈ u) : p.2 ≤ p.1 ∧ p.1 < n+1+os.length := by
    obtain ⟨hq,hs⟩ := Chronology.graph_ok n (o::os) p (List.mem_toFinset.mp (h hp))
    rw [List.length_cons] at hs
    exact ⟨hq,Nat.lt_of_succ_lt_succ hs⟩
  refine ⟨u,h,hn,?_,?_⟩
  · intro p hp
    rw [Chronology.ok_old bits k t e r o os R z p.1 (hg p hp).2]
    exact ha p hp
  exact (Exposure.congruent u (n+1+os.length) (fun p h => (hg p h).1)
    (fun p h => (hg p h).2) _ _ (Chronology.get_old bits k t e r o os R z)).trans he

theorem detect (h : (graph n os).Nodup) (R : RingTape) (z : Chronology.Masks n)
    (hb : Fiber.broke bits t os (k,(z.1,e),R,z.2,r)) : witnessed (v os) R G z := by
  induction os with
  | nil => exact (hb trivial).elim
  | cons a ps ih =>
    have hh : (graph n (a::ps)).toFinset =
        insert (edge n ps.length a) (graph n ps).toFinset := by rw [graph,List.toFinset_cons]
    rcases Slide.failed_step bits t ps a _ hb with hp|hp
    · rw [graph,List.nodup_cons] at h
      obtain ⟨u,hu,hn,ha,he⟩ := ih h.2 hp
      exact lift bits k t e r ps a R z u (by rw [hh]; exact hu.trans (Finset.subset_insert _ _))
        hn ha he
    obtain ⟨U,hU,he⟩ := Chronology.relation bits k t e r ps a h R z hp
    refine lift bits k t e r ps a R z _ (by rw [hh];exact Finset.insert_subset_insert _ hU)
      (Finset.insert_nonempty _ _) ?_ he
    exact fun _ _ => Chronology.full _ _ _ _ _ ps (not_not.mp hp.1) _

theorem count (h : (graph n os).Nodup) {b : ℝ} (hc : budget G b) :
    (𝔼 R, 𝔼 z : Chronology.Masks n, flag (Fiber.broke bits t os (k,(z.1,e),R,z.2,r))) ≤ b := by
  have hh (p) (hp : p ∈ G) := Chronology.graph_ok n os p (List.mem_toFinset.mp hp)
  refine le_trans ?_ (transfer (m := n+1+os.length) (v os) G (fun p hp => (hh p hp).1)
    (fun p hp => (Nat.lt_succ_self _).trans (hh p hp).2)
    (Chronology.available bits k t e r os) hc)
  exact Finset.expect_le_expect fun R _ =>
    Finset.expect_le_expect fun z _ => monoFlag (detect bits k t e r os h R z)
end Circuit.Padded
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
