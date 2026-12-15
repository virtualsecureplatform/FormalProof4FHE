module
public import FormalProof4FHE.HasteBoots.WhirHonestArithmetic

@[expose] public section
/-! Successful reciprocal retries cover the registered table and zero.
Only padding outside those two cases can require an additional exclusion. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestRetries
open WhirGoldFour (K)
open WhirLookupRegistration (Setup Draws)
open WhirLookupLayout (Req assignment rows unique matched)
open WhirLookupRetry (challenges attach)
open WhirLookupWeights (row accepts row_add)
open WhirTopFraction (Row)
open WhirGkrTerminal (req)
open WhirHonestPointers (Plan input words)
open WhirHonestRepetitions (group assigned)
open WhirHonestLookup (Group)
open MatrixFold (Cube)
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirForkExecution (Passed)
noncomputable section

variable {s : Setup} {r : ℕ} (ds : Draws s)

def Accepted := ∀ g, accepts (attach (rows s.keys g) (ds g).1) (ds g).2 = true

theorem accepted (pr : Digest) (fuel attempts : ℕ) {w : World} {log : List Observation}
    {pre post : Input}
    (h : Passed w log (challenges pr fuel attempts _ (rows s.keys) pre) (post,ds)) :
    Accepted ds := (WhirLookupRetry.decoded pr fuel h).2.1

theorem allowed (h : Accepted ds) (i : Row s) (vs : List NativeFields.Goldilocks)
    (ok : vs ∈ (s.keys.get (req i)).table ∨ row (ds (assignment s.keys i)).1 1 0 vs = 0) :
    let yz := ds (assignment s.keys i)
    row yz.1 1 yz.2 vs ≠ 0 := by
  let g := assignment s.keys i
  have accept := h g
  unfold accepts at accept
  obtain ⟨nz,good⟩ := of_decide_eq_true accept
  dsimp only
  rw [row_add]
  rcases ok with mem|zero
  · have e : (unique s.keys).get (group s.keys g) = s.keys.get (req i) := by
      rw [show group s.keys g = WhirLookupLayout.rep s.keys (req i) from assigned s.keys i,
        matched]
    rw [← e] at mem
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp mem
    exact good j
  · rw [zero,add_zero]
    exact nz

variable (x : Plan s r)

def ValidPadding := ∀ j u, x.desc.logical j ≤ (FlatMatrixFold.index _ u).val →
  (input x).raw j u ∈ (s.keys.get j).table ∨ ∀ y : K, row y 1 0 ((input x).raw j u) = 0

theorem zeros (vs : List NativeFields.Goldilocks) (h : ∀ v ∈ vs, v = 0)
    (y power : K) : row y power 0 vs = 0 := by
  induction vs generalizing power with
  | nil => rfl
  | cons v vs ih =>
    rw [row,h v (by simp),map_zero,mul_zero,add_zero]
    exact ih (fun t ht => h t (List.mem_cons_of_mem _ ht)) _

theorem padded (h : ∀ j u, x.desc.logical j ≤ (FlatMatrixFold.index _ u).val →
    ∀ v ∈ (input x).raw j u, v = 0) : ValidPadding x :=
  fun j u le => Or.inr fun y => zeros _ (h j u le) y 1

theorem cell (i : Row s) (u : Cube (s.layers+1)) :
    let yz := ds (assignment s.keys i)
    row yz.1 1 yz.2 ((input x).raw (req i) u) =
      WhirGkrBooks.evaluate x.desc (words x) ds i 1 u := by
  simp only [input,WhirHonestPointers.raw,WhirHonestColumns.evaluated,
    WhirHonestPointers.loaded]
  rfl

theorem active (h : Accepted ds) (i : Row s) (u : Cube (s.layers+1))
    (lt : (FlatMatrixFold.index _ u).val < x.desc.logical (req i)) :
    WhirGkrBooks.evaluate x.desc (words x) ds i 1 u ≠ 0 :=
  (cell ds x i u) ▸ allowed ds h i _ (Or.inl (x.member (req i) u lt))

theorem nonzero (h : Accepted ds) (padding : ValidPadding x) (i : Row s) :
    WhirGkrTree.Nonzero (WhirGkrBooks.evaluate x.desc (words x) ds) i := by
  intro u
  rcases lt_or_ge (FlatMatrixFold.index _ u).val (x.desc.logical (req i)) with lt|le
  · exact active ds x h i u lt
  · have e := cell ds x i u
    dsimp only at e
    rw [← e]
    apply allowed ds h i
    exact (padding _ _ le).imp_right fun hz => hz _

end
end FormalProof4FHE.HasteBoots.WhirHonestRetries
