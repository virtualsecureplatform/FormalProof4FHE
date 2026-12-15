module
public import FormalProof4FHE.HasteBoots.WhirHonestRetries

@[expose] public section
/-! Exact residual exclusions per challenge for arbitrary padding.
The set is determined by the source plan, group and tuple challenge. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestPadding
open WhirGoldFour (K)
open WhirLookupRegistration (Setup Draws)
open WhirLookupLayout (assignment)
open WhirLookupWeights (row row_add)
open WhirTopFraction (Row)
open WhirGkrTerminal (req)
open WhirHonestPointers (Plan input words)
open WhirHonestLookup (Group)
open WhirHonestRetries (Accepted ValidPadding allowed cell active)
open WhirGkrTree (Nonzero)
open MatrixFold (Cube)
open Finset
open scoped Classical
noncomputable section

variable {s : Setup} {r : ℕ} (x : Plan s r) (g : Group s) (y : K)

abbrev Position (s : Setup) := Row s × Cube (s.layers+1)

def compressed (p : Position s) := row y 1 0 ((input x).raw (req p.1) p.2)

def padding : Finset (Position s) :=
  univ.filter fun p => assignment s.keys p.1 = g ∧
    x.desc.logical (req p.1) ≤ (FlatMatrixFold.index _ p.2).val

def uncovered : Finset (Position s) :=
  (padding x g).filter fun p =>
    (input x).raw (req p.1) p.2 ∉ (s.keys.get (req p.1)).table ∧ compressed x y p ≠ 0

def excluded := (uncovered x g y).image fun p => -compressed x y p

theorem bound : (excluded x g y).card ≤ (padding x g).card :=
  card_image_le.trans (card_le_card (filter_subset _ _))

theorem empty (h : ValidPadding x) : excluded x g y = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro z hz
  obtain ⟨p,hp,_⟩ := mem_image.mp hz
  obtain ⟨mem,miss,nz⟩ := mem_filter.mp hp
  exact (h _ _ (mem_filter.mp mem).2.2).elim miss (fun e => nz (e y))

variable (ds : Draws s)

def Avoids := ∀ j, (ds j).2 ∉ excluded x j (ds j).1

theorem automatic (h : ValidPadding x) : Avoids x ds := by
  intro j
  rw [empty x j _ h]
  exact notMem_empty _

theorem criterion (h : Accepted ds) :
    (∀ i, Nonzero (WhirGkrBooks.evaluate x.desc (words x) ds) i) ↔ Avoids x ds := by
  constructor
  · intro nz j bad
    obtain ⟨⟨i,u⟩,mem,eq⟩ := mem_image.mp bad
    have same : assignment s.keys i = j := (mem_filter.mp (mem_filter.mp mem).1).2.1
    have v := cell ds x i u
    dsimp only at v
    apply nz i u
    rw [← v,same,row_add,← eq]
    exact neg_add_cancel _
  · intro safe i u
    rcases lt_or_ge (FlatMatrixFold.index _ u).val (x.desc.logical (req i)) with lt|le
    · exact active ds x h i u lt
    have v := cell ds x i u
    dsimp only at v
    rw [← v]
    by_cases ok : (input x).raw (req i) u ∈ (s.keys.get (req i)).table ∨
        compressed x (ds (assignment s.keys i)).1 (i,u) = 0
    · exact allowed ds h i _ ok
    intro zero
    rw [row_add] at zero
    apply safe (assignment s.keys i)
    refine mem_image.mpr ⟨(i,u),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,rfl,le⟩,
      not_or.mp ok⟩,?_⟩
    exact (eq_neg_of_add_eq_zero_left zero).symm

end
end FormalProof4FHE.HasteBoots.WhirHonestPadding
