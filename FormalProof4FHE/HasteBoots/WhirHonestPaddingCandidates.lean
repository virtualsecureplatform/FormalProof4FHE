module
public import FormalProof4FHE.HasteBoots.WhirHonestRetryRisk

@[expose] public section
/-! Charge only distinct padded raw entries outside the table that
can compress to a nonzero value. Repetitions and aliases count once. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestPaddingCandidates
open NativeFields (Goldilocks)
open WhirGoldFour (K)
open WhirLookupRegistration (Setup)
open WhirLookupLayout (Req)
open WhirLookupWeights (row)
open WhirHonestLookup (Group)
open WhirHonestPointers (Plan input)
open WhirHonestPadding (excluded)
open WhirHonestRetries (ValidPadding)
open WhirGkrTerminal (req)
open MatrixFold (Cube)
open Finset
open scoped Classical
noncomputable section

abbrev Pool := Finset (List Goldilocks)

def targets (pool : Pool) (y : K) : Finset K := pool.image (fun vs => -row y 1 0 vs)

def test (pool : Pool) (y z : K) := z ∈ targets pool y

private theorem filtered {T : Type} [Fintype T] (p : T → Prop) [DecidablePred p]
    (s : Finset T) (h : ∀ z, p z → z ∈ s) : (univ.filter p).card ≤ s.card :=
  card_le_card fun _ hz => h _ (mem_filter.mp hz).2

theorem small (pool : Pool) (y : K) :
    (univ.filter (test pool y)).card ≤ pool.card :=
  (filtered (test pool y) (targets pool y) (fun _ h => h)).trans card_image_le

variable {s : Setup} {r : ℕ} (x : Plan s r)

abbrev Cell (s : Setup) := Req s.keys × Cube (s.layers+1)

def raw (p : Cell s) := (input x).raw p.1 p.2

def positions : Finset (Cell s) :=
  univ.filter fun p => x.desc.logical p.1 ≤ (FlatMatrixFold.index _ p.2).val

def candidates : Pool :=
  ((positions x).filter fun p => raw x p ∉ (s.keys.get p.1).table ∧
    ∃ y : K, row y 1 0 (raw x p) ≠ 0).image (raw x)

theorem count : (candidates x).card ≤ (positions x).card :=
  card_image_le.trans (card_le_card (filter_subset _ _))

theorem empty : candidates x = ∅ ↔ ValidPadding x := by
  constructor
  · intro eq j u le
    by_cases mem : (input x).raw j u ∈ (s.keys.get j).table
    · exact Or.inl mem
    right
    intro y
    by_contra nz
    have hit : (input x).raw j u ∈ candidates x :=
      mem_image.mpr ⟨(j,u),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,le⟩,mem,y,nz⟩,rfl⟩
    rw [eq] at hit
    exact notMem_empty _ hit
  · intro valid
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    obtain ⟨p,hp,_⟩ := mem_image.mp hv
    obtain ⟨mem,miss,y,nz⟩ := mem_filter.mp hp
    exact (valid p.1 p.2 (mem_filter.mp mem).2).elim miss (fun zero => nz (zero y))

theorem covers {pool : Pool} (sub : candidates x ⊆ pool) (g : Group s) (y z : K)
    (hz : z ∈ excluded x g y) : test pool y z := by
  obtain ⟨⟨i,u⟩,hit,eq⟩ := mem_image.mp hz
  obtain ⟨mem,miss,nz⟩ := mem_filter.mp hit
  have pad := (mem_filter.mp mem).2.2
  apply mem_image.mpr
  exact ⟨raw x (req i,u),sub (mem_image.mpr ⟨(req i,u),
    mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,pad⟩,miss,y,nz⟩,rfl⟩),eq⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestPaddingCandidates
