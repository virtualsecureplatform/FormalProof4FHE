module
public import FormalProof4FHE.TFHE.PBSLeafLabels
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Leaf
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
open Chronology (read)
open Signed (marks)
open Grouped (targets high low)

def pool (s : Finset Op) (f : ℕ → Space) :=
  s.toList.map (read (fun j => encode (f j)))

theorem collision (s : Finset Op) (f : ℕ → Space) (p : Op)
    (hp : p ∉ s) (h : label (f p.1) (f p.2) ∈ targets s f) :
    ¬Free ⟨pool s f,read (fun j => encode (f j)) p⟩ := by
  obtain ⟨u,hu,he⟩ := Finset.mem_image.mp h
  have ht := Finset.mem_powerset.mp hu
  have hn : p ∉ u := fun h => hp (ht h)
  have hm : edgesum (insert p u) (fun j => Smooth.suffix (encode (f j))) = 0 := by
    simp only [recover,edgesum,Finset.sum_insert hn]
    rw [←he,edgesum,neg_add_cancel]
  rintro ⟨d,hd,hc⟩
  let g := fun j => encode (f j)
  change coeff (read g p) d = 1 at hc
  have hx := sum_zero g _ hm d
  have hz : ∑ q ∈ u, bitRow (read g q) d = 0 := by
    refine Finset.sum_eq_zero fun q hq => ?_
    have h₁ := hd (read g q) (List.mem_map.mpr ⟨q,Finset.mem_toList.mpr (ht hq),rfl⟩)
    rw [bitRow,h₁,map_zero]
  rw [Finset.sum_insert hn,hz,add_zero,bitRow,hc,map_one] at hx
  exact one_ne_zero hx

theorem pool_eq (s : Finset Op) (a : ℕ) (f g : ℕ → Space)
    (hs : orderedEdges s) (hl : ∀ q ∈ s, q.1 < a) (h : ∀ j < a, f j = g j) :
    pool s f = pool s g := by
  apply List.map_congr_left
  intro q hq
  have hm := Finset.mem_toList.mp hq
  rw [Chronology.read,Chronology.read,h _ (hl q hm),h _ ((hs q hm).trans_lt (hl q hm))]

def probe (f : ℕ → Space) (a b : ℕ) (x : Space) :=
  label x (if b = a then x else f b)

theorem listed (s : Finset Op) (a b : ℕ)
    (hs : orderedEdges s) (hl : ∀ q ∈ s, q.1 < a) (hb : b ≤ a)
    (f : ℕ → Space) (x : Space) (h : probe f a b x ∈ targets s f) :
    ∃ i, marks (History.combine (decide (b = a)) (encode x) (encode (f b))) =
      Parity.menu s.card (pool s f) i := by
  let g := replaceAt a f x
  have hg : ∀ j < a, g j = f j := fun j hj => by simp [g,replaceAt,hj.ne]
  have hp : (a,b) ∉ s := fun hp => (lt_irrefl a) (hl _ hp)
  have ht : label (g a) (g b) ∈ targets s g := by
    rw [Grouped.same s a hs hl g f hg]
    simpa only [g,replaceAt,ite_true,probe] using h
  have hh := collision s g (a,b) hp ht
  rw [pool_eq s a g f hs hl hg] at hh
  have hr : Chronology.read (fun j => encode (g j)) (a,b) =
      History.combine (decide (b = a)) (encode x) (encode (f b)) := by
    rcases lt_or_eq_of_le hb with hh|rfl
    · simp [g,Chronology.read,replaceAt,hh.ne,History.combine]
    simp [g,Chronology.read,replaceAt,History.combine]
  rw [hr] at hh
  exact Parity.listed _ _ (by simp [pool]) _ hh

theorem stable (f g : ℕ → Space) (a b : ℕ) (hb : b ≤ a) (x : Space)
    (h : ∀ j < a, f j = g j) :
    probe f a b x = probe g a b x := by
  rcases lt_or_eq_of_le hb with hh|rfl
  · rw [probe,probe,h b hh]
  simp [probe]
end Circuit.Leaf
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
