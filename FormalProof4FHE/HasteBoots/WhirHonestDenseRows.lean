module
public import FormalProof4FHE.HasteBoots.WhirHonestDenseBook

@[expose] public section
/-! Invert the rank in a table. Every requested physical row has
exactly one logical source, including tables with zero requests. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestDenseRows
open WhirStageWire (Shape Book)
open WhirStageOffsets (Table prior bound)
open WhirHonestDenseRanks (Capacity table unique)
open WhirHonestDenseBook (route dense)
noncomputable section

variable {sh : Shape} {p r t : ℕ} (bk : Book sh p r t)
    (j : Fin (t+1)) (v : Table sh (finCongr bk.count j))

def size := ∑ i, table bk j v i

abbrev Hit := {i : Fin r // table bk j v i = 1}

def rank (x : Hit bk j v) : Fin (size bk j v) :=
  ⟨prior (table bk j v) x.val,by
    have le := bound (table bk j v) x.val
    rw [x.property] at le
    exact le⟩

theorem card : Fintype.card (Hit bk j v) = size bk j v := by
  rw [Fintype.card_subtype]
  have eq := Finset.sum_filter (s := Finset.univ) (fun i => table bk j v i = 1) (fun _ => (1 : ℕ))
  simp only [Finset.sum_const,smul_eq_mul,mul_one] at eq
  rw [eq]
  apply Finset.sum_congr rfl
  intro i _
  unfold table
  cases (bk.parts j).route i with
  | inl x => by_cases h : x.table = v <;> simp [h]
  | inr y => simp

theorem bijective : Function.Bijective (rank bk j v) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,by rw [Fintype.card_fin,card]⟩
  intro x y eq
  exact Subtype.ext (unique (table bk j v) x.property y.property (congrArg Fin.val eq))

def inverse := (Equiv.ofBijective (rank bk j v) (bijective bk j v)).symm

def row (n : Fin (size bk j v)) := (inverse bk j v n).val

theorem number (n : Fin (size bk j v)) : prior (table bk j v) (row bk j v n) = n.val :=
  congrArg Fin.val ((Equiv.ofBijective (rank bk j v) (bijective bk j v)).apply_symm_apply n)

theorem assigned (cap : Capacity bk) (n : Fin (size bk j v)) :
    ∃ ref, ((dense bk cap).parts j).route (row bk j v n) = .inl ref ∧
      ref.table = v ∧ ref.row = n.val := by
  have hit : table bk j v (row bk j v n) = 1 := (inverse bk j v n).property
  change ∃ ref, route bk cap j (row bk j v n) = .inl ref ∧ _
  unfold route
  split <;> rename_i x eq
  · have vt : x.table = v := by simpa [table,eq] using hit
    exact ⟨_,rfl,vt,by dsimp only; rw [vt,number]⟩
  · simp [table,eq] at hit

end
end FormalProof4FHE.HasteBoots.WhirHonestDenseRows
