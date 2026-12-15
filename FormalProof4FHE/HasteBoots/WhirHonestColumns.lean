module
public import FormalProof4FHE.HasteBoots.WhirHonestRepetitions

@[expose] public section
/-! Read the uncompressed lookup entry from the physical source.
Tuple and affine lookups both use the verifier's row evaluation. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestColumns
open WhirGoldFour (K)
open NativeFields (Goldilocks)
open WhirGkrTerminal (Column compression Data)
open WhirLookupWeights (row)
open WhirPulled (Shape lift)
open WhirLiftSource (Tables)
open WhirLookupRegistration (Setup)
open MatrixFold (Cube)
open LookupSourceFlattening (flatten)
noncomputable section

def entry {D : Type} (v : D → Goldilocks) : Column D → List Goldilocks
  | .tuple _ slot => List.ofFn fun i => v (slot i)
  | .affine off _ terms => [off + ∑ i, (terms i).1 * v (terms i).2]

theorem tuple (y : K) (n : ℕ) (v : Fin n → Goldilocks) (p z : K) :
    row y p z (List.ofFn v) = z + p * ∑ i, y^i.val * lift (v i) := by
  induction n generalizing p z with
  | zero => simp [row]
  | succ n ih =>
    rw [List.ofFn_succ,row,ih,Fin.sum_univ_succ]
    simp only [Fin.val_zero,pow_zero,one_mul,Fin.val_succ,pow_succ',mul_assoc,
      ← Finset.mul_sum,mul_add,add_assoc]

theorem evaluated {D : Type} (y z : K) (v : D → Goldilocks) (col : Column D) :
    row y 1 z (entry v col) = z + compression y (fun i => lift (v i)) col := by
  cases col with
  | tuple n slot => rw [entry,tuple,one_mul,compression]
  | affine off n terms => simp [entry,row,compression,lift,map_sum]

def base {k : ℕ} (sh : Shape k) (t : WhirPulled.Table sh) : Cube k → Goldilocks :=
  (show sh.bits + sh.vars = k by rw [Nat.add_comm,sh.size]) ▸ flatten sh.width t

theorem lifted {k : ℕ} (sh : Shape k) (t : WhirPulled.Table sh) (u : Cube k) :
    lift (base sh t u) = WhirGkrTree.full sh t u := by
  revert t u
  rcases sh with ⟨b,p,v,w,h⟩
  have size : b+v = k := (Nat.add_comm _ _).trans h
  cases size
  intro t u
  rfl

variable {s : Setup} (d : Data s) (t : Tables d)

def values (u : Cube (s.layers+1)) (r : WhirUsedSources.Id d.bank) :=
  base d.shape (t (d.bank.root r)) u

def source (r : WhirLookupLayout.Req s.keys) (u : Cube (s.layers+1)) :=
  entry (values d t u) (d.columns r)

theorem denominator {n m : ℕ} (c : WhirGkrLayout.Chain s n m)
    (i : WhirTopFraction.Row s) (u : Cube (s.layers+1)) :
    let yz := WhirGkrTerminal.challenge c i
    row yz.1 1 yz.2 (source d t (WhirGkrTerminal.req i) u) = WhirGkrTree.leaf c d t i 1 u := by
  simp only [source,evaluated,values,lifted]
  rfl

end
end FormalProof4FHE.HasteBoots.WhirHonestColumns
