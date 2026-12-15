module
public import FormalProof4FHE.HasteBoots.WhirHonestGuardedWriter

@[expose] public section
/-! Keep all cells read by active lookup columns and clear unused
cells of the source domain. This preserves every active lookup tuple. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestSparseSource
open NativeFields (Goldilocks)
open NativeRootMessage (Digest)
open WhirGkrTerminal (Column)
open WhirHonestColumns (entry)
open WhirJointSource (Values)
open WhirLookupRegistration (Setup)
open WhirLookupLayout (Req)
open WhirHonestPointers (Plan get raw input)
open MatrixFold (Cube)
open scoped Classical
noncomputable section

def uses : Column Digest → Digest → Prop
  | .tuple _ slot, d => ∃ i, slot i = d
  | .affine _ _ terms, d => ∃ i, (terms i).2 = d

theorem agrees (col : Column Digest) (v v' : Digest → Goldilocks)
    (eq : ∀ d, uses col d → v d = v' d) : entry v col = entry v' col := by
  cases col with
  | tuple n slot =>
    unfold entry
    exact congrArg List.ofFn (funext fun i => eq (slot i) ⟨i,rfl⟩)
  | affine off n terms =>
    unfold entry
    have same (i : Fin n) := eq (terms i).2 ⟨i,rfl⟩
    simp only [same]

variable {s : Setup} {r : ℕ} (x : Plan s r)

abbrev Cell (r : ℕ) := Fin r × Fin (2^18)

def Live (c : Cell r) := ∃ j u d, (FlatMatrixFold.index _ u).val < x.desc.logical j ∧
    uses (x.desc.columns j) d ∧ x.layout d u = some c

def rows : Values r := fun i n =>
  if lt : n < 2^18 then
    if Live x (i,⟨n,lt⟩) then x.v i n else 0
  else x.v i n

theorem read (c : Cell r) :
    get (rows x) (some c) = if Live x c then get x.v (some c) else 0 := by
  rcases c with ⟨i,n⟩
  change rows x i n.val = _
  rw [rows,dite_eq_left n.isLt]
  rfl

variable (j : Req s.keys) (u : Cube (s.layers+1))

theorem active (lt : (FlatMatrixFold.index _ u).val < x.desc.logical j) :
    raw x.desc x.layout (rows x) j u = raw x.desc x.layout x.v j u := by
  apply agrees
  intro d hd
  cases eq : x.layout d u with
  | none => rfl
  | some c =>
    rw [read,ite_eq_left (show Live x c from ⟨j,u,d,lt,hd,eq⟩)]

def clean : Plan s r :=
  {x with v := rows x
          member := fun k y lt => (active x k y lt).symm ▸ x.member k y lt}

theorem stable : rows (clean x) = rows x := by
  funext i n
  by_cases lt : n < 2^18
  · have same : Live (clean x) (i,⟨n,lt⟩) = Live x (i,⟨n,lt⟩) := rfl
    by_cases live : Live x (i,⟨n,lt⟩)
    · rw [rows,dite_eq_left lt,same,ite_eq_left live]
      rfl
    · rw [rows,dite_eq_left lt,same,ite_eq_right live,rows,dite_eq_left lt,ite_eq_right live]
  · rw [rows,dite_eq_right lt]
    rfl

end
end FormalProof4FHE.HasteBoots.WhirHonestSparseSource
