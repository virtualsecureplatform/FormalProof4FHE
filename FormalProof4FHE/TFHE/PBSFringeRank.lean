module
public import FormalProof4FHE.TFHE.PBSFringeFill
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Fringe
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
open Padded (fill witnessed include_witness)
variable {m : ℕ} {ρ : Type} [Fintype ρ] [Nonempty ρ] (v : Exposure.Trace ρ) (s : Finset Op)

def prepared := ∀ p ∈ s, Seam.ready v p.1 ∧ Seam.ready v p.2

omit [Nonempty ρ] in
theorem inherit_set {s w : Finset Op} (h : prepared v s) (hw : w ⊆ s) : prepared v w :=
  fun e he => h e (hw he)

def budget (b : ℝ) :=
  ∀ {σ : Type} [Fintype σ] [Nonempty σ] (w : Exposure.Trace σ),
    prepared w s → Grouped.cost w s ≤ b

/-- The price for one event on the completed graph covers the union
of all first losses, with no factor for the number of prefixes. -/
theorem padding (hs : orderedEdges s) (hl : ∀ p ∈ s, p.1 < m)
    (h : ∀ i < m, Seam.ready v i) {b : ℝ} (hc : budget s b) :
    (𝔼 S, 𝔼 z, flag (witnessed v S s z)) ≤ b := by
  choose β hf hn G hg using fun i : Fin m => h i i.isLt
  let _ : ∀ i, Fintype (β i) := hf
  let _ : ∀ i, Nonempty (β i) := hn
  have ha (i : Fin m) : Seam.ready (fill v (unused G)) i :=
    ⟨β i,hf i,hn i,G i,all v G i (hg i).1,(hg i).2⟩
  have hw : prepared (fill v (unused G)) s := fun e he =>
    ⟨ha ⟨_,hl _ he⟩,ha ⟨_,(hs e he).trans_lt (hl _ he)⟩⟩
  refine le_trans ?_ (hc (fill v (unused G)) hw)
  apply Finset.expect_le_expect
  intro S _
  rw [←Finset.univ_product_univ,Finset.expect_product]
  apply Finset.le_expect Finset.univ_nonempty
  intro x _
  exact Finset.expect_le_expect fun z _ => monoFlag (include_witness v (unused G) S s hs hl x z)

section
open Chronology (graph edge)
variable {n : ℕ} (bits : Fin (n+1) → Bool) (k : Secret) (t : Twiddles)
  (e : Fin (n+1) → Word) (r : RowWords)
variable (os : List Op) (o : Op)
local notation "v" => Chronology.trace bits k t e r
local notation "G" => List.toFinset (Chronology.graph n os)

theorem count_bad (h : (graph n os).Nodup) {b : ℝ} (hc : budget G b) :
    (𝔼 R, 𝔼 z : Chronology.Masks n, flag (Fiber.broke bits t os (k,(z.1,e),R,z.2,r))) ≤ b := by
  have hh (p) (hp : p ∈ G) := Chronology.graph_ok n os p (List.mem_toFinset.mp hp)
  refine le_trans ?_ (padding (m := n+1+os.length) (v os) G (fun p hp => (hh p hp).1)
    (fun p hp => (Nat.lt_succ_self _).trans (hh p hp).2)
    (Seam.available bits k t e r os) hc)
  exact Finset.expect_le_expect fun R _ =>
    Finset.expect_le_expect fun z _ => monoFlag (Padded.detect bits k t e r os h R z)
end
section
open Hybrid (Registers Bits)
variable (t : Twiddles) (d : ℕ) {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock)
variable (os : List Op) (o : Op) (tail : List Op)

open Chronology (graph)
local notation "G" => List.toFinset (graph n os)

theorem rank (h : (graph n os).Nodup) {b : ℝ} (hb : 0 ≤ b) (hc : budget G b) :
    (stockLaw rows (n+1)).real (Set.ofPred (Fiber.broke bits t os)) ≤ b := by
  apply Gates.average _ _ hb
  intro k
  rw [← (Layer.reordered rows (n+1)).measureReal_eq (p := fun z => Fiber.broke bits t os (k,z))
    ((Set.to_countable _).measurableSet)]
  apply Gates.average _ _ hb
  rintro ⟨e,r⟩
  rw [uniform_mean,← Finset.univ_product_univ,Finset.expect_product]
  have hu := count_bad bits k t e r os h hc
  simp only [Chronology.Masks,← Finset.univ_product_univ,Finset.expect_product] at hu ⊢
  rw [Finset.expect_comm] at hu
  exact hu
end
end Circuit.Fringe
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
