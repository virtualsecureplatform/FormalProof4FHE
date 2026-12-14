module
public import FormalProof4FHE.HasteBoots.WhirTableSlots

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirTableRows
open NativeRootMessage (Digest)
open WhirLiftCache (Group Groups Block)
open WhirTableSlots (Tables Valid count table key slot member own at_slot)
open WhirMainColumns (Columns)
open WhirMultiProof (Raw)
noncomputable section

variable {n cap : ℕ} (a : Tables n) (ok : Valid a cap)

def offset {m : ℕ} (h : Fin m → ℕ) (i : Fin m) :=
  ∑ j : Fin i.val, h (Fin.castLE i.isLt.le j)

def height (i : Fin n) (s : Fin (count a i)) := a.rows (table a ok i s)

def group (i : Fin n) : Group := ⟨a.ctx,a.commit i,∑ s, height a ok i s⟩

def localRow (i : Fin n) (j : Fin (a.rows i)) : Fin ((group a ok i).rows) :=
  finSigmaFinEquiv (n := height a ok i)
    ⟨own a ok i,j.cast (by rw [height,at_slot])⟩

def globalRow (i : Fin n) (j : Fin (a.rows i)) : Fin (∑ i, a.rows i) :=
  finSigmaFinEquiv (n := a.rows) ⟨i,j⟩

theorem local_offset (i : Fin n) (j : Fin (a.rows i)) :
    (localRow a ok i j).val = offset (height a ok i) (own a ok i) + j.val := by
  rw [localRow,finSigmaFinEquiv_apply]
  rfl

theorem global_offset (i : Fin n) (j : Fin (a.rows i)) :
    (globalRow a i j).val = offset a.rows i + j.val := by
  rw [globalRow,finSigmaFinEquiv_apply]
  rfl

/-- One binding per table. Each bound descriptor resolves the common
tree, and the table's slot determines the offset into that tree. -/
def groups : Groups n (∑ i, a.rows i) where
  group := group a ok
  row j :=
    let x := (finSigmaFinEquiv (n := a.rows)).symm j
    ⟨x.1,localRow a ok x.1 x.2⟩

theorem address (i : Fin n) (j : Fin (a.rows i)) :
    (groups a ok).row (globalRow a i j) = ⟨i,localRow a ok i j⟩ := by
  exact congrArg (fun x : Σ i, Fin (a.rows i) =>
    (⟨x.1,localRow a ok x.1 x.2⟩ : Σ t, Fin (group a ok t).rows))
    (WhirLookupLayout.unpack a.rows ⟨i,j⟩)

variable (values : ∀ i, ℕ → Block (a.rows i) 1)

/-- Concatenate tables in slot order, preserving each table's row order. -/
def concatenate (i : Fin n) (b : ℕ) : Block (group a ok i).rows 1 := fun j =>
  let x := (finSigmaFinEquiv (n := height a ok i)).symm j
  values (table a ok i x.1) b x.2

theorem select (i : Fin n) (b : ℕ) (s : Fin (count a i)) (j : Fin (height a ok i s)) :
    concatenate a ok values i b (finSigmaFinEquiv (n := height a ok i) ⟨s,j⟩) =
      values (table a ok i s) b j := by
  exact congrArg (fun x : Σ s, Fin (height a ok i s) => values (table a ok i x.1) b x.2)
    (WhirLookupLayout.unpack (height a ok i) ⟨s,j⟩)

theorem recover (i : Fin n) (b : ℕ) (j : Fin (a.rows i)) :
    concatenate a ok values i b (localRow a ok i j) = values i b j := by
  rw [localRow,select]
  have move (l : Fin n) (h : l = i) (e : a.rows i = a.rows l) :
      values l b (j.cast e) = values i b j := by subst l; rfl
  exact move _ (at_slot a ok i) _

def columns (paths : Fin (WhirTableSlots.order a).length → List Digest)
    (mask : ℕ → Block 4 1) (aux : List Digest) : Columns (groups a ok) where
  vals := concatenate a ok values
  desc := a.desc
  paths i := paths ⟨WhirTableSlots.index a i,WhirTableSlots.lt a i⟩
  mask := mask
  aux := aux

open WhirGoldFour (K)
open WhirMultiProof (baseValue extValue)
open WhirPulled (lift)
open WhirVeilWire (blocks block)
open InputIndexedOracle (Input)

theorem by_table (f : Fin (∑ i, a.rows i) → K) :
    ∑ h, f h = ∑ i, ∑ j, f (globalRow a i j) := by
  rw [← (finSigmaFinEquiv (n := a.rows)).sum_comp f,Fintype.sum_sigma]
  rfl

theorem combined (paths : Fin (WhirTableSlots.order a).length → List Digest)
    (mask : ℕ → Block 4 1) (aux : List Digest) (xs : Input)
    (t : Fin (∑ i, a.rows i) → K) (u : Fin (blocks xs).length) (j : Fin 2) :
    WhirMainColumns.combined (groups a ok) (columns a ok values paths mask aux) xs t u j =
      let b := (block xs u).val
      extValue (fun d => mask b d j) +
        ∑ i, ∑ l, t (globalRow a i l) * lift (baseValue (values i b l j)) := by
  unfold WhirMainColumns.combined
  dsimp only
  rw [by_table a]
  apply congrArg (_ + ·)
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  rw [address a ok i l]
  simp only [columns]
  rw [recover a ok values i _ l]

end
end FormalProof4FHE.HasteBoots.WhirTableRows
