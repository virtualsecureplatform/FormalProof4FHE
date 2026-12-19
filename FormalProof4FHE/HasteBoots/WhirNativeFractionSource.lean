module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionCost
public import FormalProof4FHE.HasteBoots.WhirNativeTableLayout

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionSource
open WhirLookupRegistration (Setup Draws)
open WhirGkrLayout (Chain)
open WhirGoldFour (K)
open WhirTopFraction (Row)
open WhirGkrTerminal (req)
open WhirLookupLayout (Req rows assignment count)
open WhirHonestPointers (Plan raw)
open WhirNativeFractionTree (Copies Same)
open WhirHonestChainWriter (leaves)
open WhirLookupWeights (row)
open WhirNativeTableLayout (requestBase)
open MatrixFold (Cube)
noncomputable section

variable {s : Setup} {n m r : ℕ} (c : Chain s n m) (p : Plan s r)

/-- All entries of the native layouts are active. Padded positions
compare the padded value and still have numerator one. -/
def Full := ∀ (i : Req s.keys) (u : Cube (s.layers+1)),
    (FlatMatrixFold.index _ u).val < p.desc.logical i

def Repeated := ∀ (i : Req s.keys) (u v : Cube (s.layers+1)), Same u v →
    raw p.desc p.layout p.v i u = raw p.desc p.layout p.v i v

def pos (i : Req s.keys) (u : Cube (s.layers+1)) :=
  (s.keys.get i).table.idxOf (raw p.desc p.layout p.v i u)

def bin (i : Req s.keys) (u : Cube (s.layers+1)) :=
  requestBase s.keys i + pos p i u

theorem numerator (full : Full p) (i : Row s) (u : Cube (s.layers+1)) :
    leaves c p i 0 u = 1 := ite_eq_left (full (req i) u)

theorem denominator (i : Row s) (u : Cube (s.layers+1)) :
    let d := c.stage.draws (assignment s.keys i)
    leaves c p i 1 u = row d.1 1 d.2 (raw p.desc p.layout p.v (req i) u) := by
  simp only [raw,WhirHonestColumns.evaluated,WhirHonestPointers.loaded]
  rfl

theorem copies (full : Full p) (rep : Repeated p) : Copies (leaves c p) := by
  intro i l a b h
  fin_cases l
  · change leaves c p i 0 a = leaves c p i 0 b
    rw [numerator _ _ full,numerator _ _ full]
  · change leaves c p i 1 a = leaves c p i 1 b
    rw [denominator,denominator,rep _ a b h]

theorem chosen (i : Row s) :
    let t := rows s.keys (assignment s.keys i)
    t.start = requestBase s.keys (req i) ∧ List.ofFn t.data = (s.keys.get (req i)).table := by
  obtain ⟨⟨j,l⟩,rfl⟩ := (finSigmaFinEquiv (n := WhirLookupLayout.requests s.keys)).surjective i
  have e : req (s := s) (finSigmaFinEquiv (n := WhirLookupLayout.requests s.keys) ⟨j,l⟩) = j := by
    simp [req]
  rw [e]
  exact WhirLookupLayout.table s.keys j l

def stored (s : Setup) (ds : Draws s) (g : Fin (count s.keys)) :=
  List.ofFn fun j => row (ds g).1 1 (ds g).2 ((rows s.keys g).data j)

theorem address (full : Full p) (i : Row s) (u : Cube (s.layers+1)) :
    let g := assignment s.keys i
    let a := pos p (req i) u
    bin p (req i) u = (rows s.keys g).start + a ∧
      (stored s c.stage.draws g)[a]? = some (leaves c p i 1 u) := by
  have h := chosen i
  refine ⟨by rw [bin,h.1],?_⟩
  have lt : pos p (req i) u < (s.keys.get (req i)).table.length :=
    List.idxOf_lt_length_iff.mpr (p.member _ _ (full _ _))
  let g := assignment s.keys i
  have eq : stored s c.stage.draws g = (s.keys.get (req i)).table.map
      (row (c.stage.draws g).1 1 (c.stage.draws g).2) := by
    rw [← h.2,List.map_ofFn]
    rfl
  change (stored s c.stage.draws g)[pos p (req i) u]? = _
  rw [eq,List.getElem?_map,List.getElem?_eq_getElem lt,denominator]
  unfold pos at lt ⊢
  rw [List.getElem_idxOf lt]
  rfl

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionSource
