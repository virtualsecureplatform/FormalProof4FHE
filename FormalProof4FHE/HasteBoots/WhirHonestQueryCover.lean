module
public import FormalProof4FHE.HasteBoots.WhirHonestQueryRisk
public import FormalProof4FHE.HasteBoots.WhirHonestGuardBudget

@[expose] public section
/-! The least common candidate set for a digest-selected recipe.
Repeated lookup groups share their representative's table rows. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestQueryCover
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirFixedAssignment (Fixed)
open WhirHonestPackageRun (InputPlan)
open WhirHonestPackageSampler (left right)
open WhirHonestProducerRisk (pool tables)
open WhirHonestPaddingCandidates (Pool)
open WhirHonestRetries (ValidPadding)
open WhirLookupRegistration (Setup)
open WhirLookupLayout (Rep repetitions heights unique)
open WhirHonestRetryRisk (risk)
open Finset
open scoped Classical
noncomputable section

private def group (s : Setup) (g : Rep s.keys) : Pool :=
  univ.image (fun j : Fin (heights s.keys g) => ((unique s.keys).get g).table.get j)

theorem table_size (s : Setup) : (tables s).card ≤ WhirLookupLayout.length s.keys := by
  have sub : tables s ⊆ univ.biUnion (group s) := by
    intro row mem
    obtain ⟨i,_,hit⟩ := mem_biUnion.mp mem
    exact mem_biUnion.mpr
      ⟨((finSigmaFinEquiv (n := repetitions s.keys)).symm i).1,mem_univ _,hit⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum ?_))
  intro g _
  exact card_image_le.trans (by rw [card_univ,Fintype.card_fin])

variable (u : Fixed) (recipes : Digest → InputPlan u)

def allKeys : Finset Digest := @Finset.univ Digest (Fintype.ofFinite Digest)

private theorem present (r : Digest) : r ∈ allKeys :=
  @Finset.mem_univ Digest (Fintype.ofFinite Digest) r

def cover : Pool := allKeys.biUnion fun r => pool (recipes r)

theorem included (r : Digest) : pool (recipes r) ⊆ cover u recipes :=
  fun _ mem => mem_biUnion.mpr ⟨r,present r,mem⟩

theorem least (s : Pool) : cover u recipes ⊆ s ↔ ∀ r, pool (recipes r) ⊆ s := by
  constructor
  · exact fun sub r => Subset.trans (included u recipes r) sub
  · intro all _ mem
    obtain ⟨r,_,h⟩ := mem_biUnion.mp mem
    exact all r h

def common : Pool := insert [] (tables u.base.br ∪ tables u.base.ks)

def size := WhirLookupLayout.length u.base.br.keys + WhirLookupLayout.length u.base.ks.keys + 1

theorem common_size : (common u).card ≤ size u :=
  (card_insert_le _ _).trans (Nat.add_le_add_right
    ((card_union_le _ _).trans (Nat.add_le_add (table_size _) (table_size _))) _)

def Padded := ∀ r, ValidPadding (left (recipes r)) ∧ ValidPadding (right (recipes r))

theorem collapse (ok : Padded u recipes) : cover u recipes = common u := by
  have eq (r : Digest) : pool (recipes r) = common u := by
    unfold pool WhirHonestGuardRisk.pool
    rw [(WhirHonestPaddingCandidates.empty _).mpr (ok r).1,
      (WhirHonestPaddingCandidates.empty _).mpr (ok r).2,union_empty,union_empty]
    rfl
  refine Subset.antisymm ((least u recipes _).mpr fun r => (eq r).subset) ?_
  exact (eq (fun _ => 0)).symm.subset.trans (included u recipes _)

theorem numeric (ok : Padded u recipes) (n : ℕ) (le : n * size u ≤ 2^127) :
    risk n 1 (cover u recipes).card ≤ 1 / 2^128 := by
  rw [collapse u recipes ok]
  apply WhirHonestGuardBudget.numeric
  rw [one_mul]
  exact (Nat.mul_le_mul_left n (common_size u)).trans le

end
end FormalProof4FHE.HasteBoots.WhirHonestQueryCover
