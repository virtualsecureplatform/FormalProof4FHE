module
public import FormalProof4FHE.HasteBoots.WhirHonestDenseRanks

@[expose] public section
/-! Allocate consecutive rows at the requested tables and vectors.
The existing cursor assigns the corresponding pad offsets. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestDenseBook
open WhirStageWire (Shape Book Present Missing)
open WhirStageOffsets (prior)
open WhirHonestDenseRanks (Capacity table vector index row_fits gap_fits unique unique_index)
open WhirHonestDestinations (key Unique check checked)
noncomputable section

variable {sh : Shape} {p r t : ℕ} (bk : Book sh p r t) (cap : Capacity bk)

def route (j : Fin (t+1)) (i : Fin r) :
    Present sh p (finCongr bk.count j) ⊕ Missing sh :=
  match eq : (bk.parts j).route i with
  | .inl x => .inl ⟨x.table,prior (table bk j x.table) i,
      row_fits bk cap x.table (by simp [table,eq]),x.off⟩
  | .inr x => .inr ⟨x.vector,⟨index (vector bk x.vector) j i,
      gap_fits bk cap x.vector (by simp [vector,eq])⟩,x.off⟩

def dense : Book sh p r t :=
  {bk with parts := fun j => {bk.parts j with route := route bk cap j}}

variable (start : ℕ)

def packed := WhirStageOffsets.book start (dense bk cap)

def destination (j : Fin (t+1)) (i : Fin r) : ℕ × ℕ × ℕ :=
  ((bk.parts j).route i).elim
    (fun x => (j.val+1,x.table.val,prior (table bk j x.table) i))
    (fun x => (0,x.vector.val,index (vector bk x.vector) j i))

theorem assigned (j : Fin (t+1)) (i : Fin r) :
    key (packed bk cap start) j i = destination bk j i := by
  unfold key packed WhirStageOffsets.book WhirStageOffsets.part dense destination
  dsimp only
  unfold route
  split <;> rename_i x eq <;> (conv_rhs => rw [eq]) <;> rfl

theorem separated : Unique (packed bk cap start) := by
  intro j i k h eq
  rw [assigned,assigned] at eq
  unfold destination at eq
  cases hx : (bk.parts j).route i with
  | inl x =>
    cases hy : (bk.parts k).route h with
    | inl y =>
      simp only [hx,hy,Sum.elim_inl,Prod.mk.injEq,Nat.succ.injEq] at eq
      obtain ⟨same,tbl,row⟩ := eq
      have jk : j = k := Fin.ext (by omega)
      subst k
      have vt : x.table = y.table := Fin.ext tbl
      rw [← vt] at row
      exact ⟨rfl,unique (table bk j x.table) (by simp [table,hx])
        (by simp [table,hy,vt]) row⟩
    | inr y => simp [hx,hy] at eq
  | inr x =>
    cases hy : (bk.parts k).route h with
    | inl y => simp [hx,hy] at eq
    | inr y =>
      simp [hx,hy] at eq
      have vt : x.vector = y.vector := Fin.ext eq.1
      have row := eq.2
      rw [← vt] at row
      exact unique_index (vector bk x.vector) (by simp [vector,hx]) (by simp [vector,hy,vt]) row

theorem passes : check (packed bk cap start) = true :=
  (checked _).mpr (separated bk cap start)

end
end FormalProof4FHE.HasteBoots.WhirHonestDenseBook
