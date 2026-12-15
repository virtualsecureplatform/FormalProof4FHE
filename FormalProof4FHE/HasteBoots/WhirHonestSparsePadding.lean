module
public import FormalProof4FHE.HasteBoots.WhirHonestSparseSource

@[expose] public section
/-! Padding in unused cells contributes the all-zero tuple or the
affine constant. The latter still needs the table or zero test. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestSparsePadding
open NativeRootMessage (Digest)
open NativeFields (Goldilocks)
open WhirGoldFour (K)
open WhirGkrTerminal (Column)
open WhirHonestColumns (entry)
open WhirLookupRegistration (Setup)
open WhirLookupLayout (Req)
open WhirHonestPointers (Plan get raw input)
open WhirHonestSparseSource (uses agrees Live rows clean active)
open WhirHonestRetries (ValidPadding zeros)
open WhirLookupWeights (row)
open WhirOtp (Memory)
open MatrixFold (Cube)
open scoped Classical
noncomputable section

def Allowed (table : List (List Goldilocks)) : Column Digest → Prop
  | .tuple _ _ => True
  | .affine off _ _ => [off] ∈ table ∨ off = 0

theorem constant (table : List (List Goldilocks)) (col : Column Digest) :
    let vs := entry (fun _ => 0) col
    (vs ∈ table ∨ ∀ y : K, row y 1 0 vs = 0) ↔ Allowed table col := by
  cases col with
  | tuple n slot =>
    exact iff_true_intro (Or.inr fun y => zeros _ (by simp [entry]) y 1)
  | affine off n terms =>
    simp [entry,Allowed,row]

variable {s : Setup} {r : ℕ} (x : Plan s r)

def Separate := ∀ (j : Req s.keys) (u : Cube (s.layers+1)),
  x.desc.logical j ≤ (FlatMatrixFold.index _ u).val →
  ∀ d, uses (x.desc.columns j) d → ∀ c, x.layout d u = some c → ¬ Live x c

def Constants := ∀ j, x.desc.logical j < 2^(s.layers+1) →
  Allowed (s.keys.get j).table (x.desc.columns j)

theorem inactive (sep : Separate x) (j : Req s.keys) (u : Cube (s.layers+1))
    (le : x.desc.logical j ≤ (FlatMatrixFold.index _ u).val) :
    (input (clean x)).raw j u = entry (fun _ => 0) (x.desc.columns j) := by
  change raw x.desc x.layout (rows x) j u = _
  apply agrees
  intro d hd
  cases eq : x.layout d u with
  | none => rfl
  | some c => rw [WhirHonestSparseSource.read,ite_eq_right (sep j u le d hd c eq)]

theorem padded (sep : Separate x) (ok : Constants x) : ValidPadding (clean x) := by
  intro j u le
  rw [inactive x sep j u le]
  exact (constant _ _).mpr (ok j (lt_of_le_of_lt le (FlatMatrixFold.index _ u).isLt))

theorem criterion (sep : Separate x) : ValidPadding (clean x) ↔ Constants x := by
  refine ⟨?_,padded x sep⟩
  intro valid j lt
  let e := FlatMatrixFold.index (s.layers+1)
  let u := e.symm ⟨x.desc.logical j,lt⟩
  have le : x.desc.logical j ≤ (e u).val := by simp [u]
  have h := valid j u le
  rw [inactive x sep j u le] at h
  exact (constant _ _).mp h

theorem histogram (a : Memory) :
    WhirHonestEntries.row (input (clean x)) a = WhirHonestEntries.row (input x) a := by
  funext i
  unfold WhirHonestEntries.row WhirHonestCounts.memory WhirHonestCounts.count
  split
  · apply congrArg (_ + ·)
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro u _
    by_cases lt : (FlatMatrixFold.index _ u).val < x.desc.logical j
    · have eq : (input (clean x)).raw j u = (input x).raw j u := active x j u lt
      simp only [eq,show (input (clean x)).logical = (input x).logical from rfl]
      split_ifs <;> rfl
    · have old : ¬ (FlatMatrixFold.index _ u).val < (input x).logical j := lt
      have new : ¬ (FlatMatrixFold.index _ u).val < (input (clean x)).logical j := lt
      simp [old,new]
  · rfl

end
end FormalProof4FHE.HasteBoots.WhirHonestSparsePadding
