module
public import FormalProof4FHE.HasteBoots.WhirHonestDestinations
public import FormalProof4FHE.HasteBoots.WhirStageOffsets

@[expose] public section
/-! Count preceding requests in each table and cross vector. Table
ranks restart at each stage. Cross ranks include all earlier stages. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestDenseRanks
open WhirStageWire (Shape Book)
open WhirStageOffsets (Stage Table Vector prior bound ordered)
noncomputable section

variable {t r : ℕ}

theorem unique {n : ℕ} (f : Fin n → ℕ) {i h : Fin n} (a : f i = 1) (b : f h = 1)
    (eq : prior f i = prior f h) : i = h := by
  rcases lt_trichotomy i h with lt|same|gt
  · have := ordered f i h lt
    omega
  · exact same
  · have := ordered f h i gt
    omega

def count (f : Fin (t+1) → Fin r → ℕ) (j : Fin (t+1)) := ∑ i, f j i

def index (f : Fin (t+1) → Fin r → ℕ) (j : Fin (t+1)) (i : Fin r) :=
  prior (count f) j + prior (f j) i

variable (f : Fin (t+1) → Fin r → ℕ) {j k : Fin (t+1)} {i h : Fin r}

theorem within (a : f j i = 1) : index f j i < prior (count f) j + count f j := by
  have le := bound (f j) i
  unfold index count
  rw [a] at le
  exact Nat.add_lt_add_left le _

theorem fits (a : f j i = 1) : index f j i < ∑ k, count f k :=
  (within f a).trans_le (bound (count f) j)

theorem ordered_index (a : f j i = 1) (lt : j < k) : index f j i < index f k h :=
  (within f a).trans_le ((ordered (count f) j k lt).trans (Nat.le_add_right _ _))

theorem unique_index (a : f j i = 1) (b : f k h = 1)
    (eq : index f j i = index f k h) : j = k ∧ i = h := by
  rcases lt_trichotomy j k with lt|same|gt
  · exact ((ordered_index f a lt).ne eq).elim
  · subst k
    exact ⟨rfl,unique (f j) a b (Nat.add_left_cancel eq)⟩
  · exact ((ordered_index f b gt).ne eq.symm).elim

variable {sh : Shape} {p : ℕ} (bk : Book sh p r t)

def table (j : Fin (t+1)) (v : Table sh (finCongr bk.count j)) (i : Fin r) : ℕ :=
  ((bk.parts j).route i).elim (fun x => if x.table = v then 1 else 0) (fun _ => 0)

def vector (v : Vector sh) (j : Fin (t+1)) (i : Fin r) : ℕ :=
  ((bk.parts j).route i).elim (fun _ => 0) (fun x => if x.vector = v then 1 else 0)

structure Capacity : Prop where
  rows : ∀ j v, (∑ i, table bk j v i) * (4+p) ≤ (sh.cells (finCongr bk.count j) v).val
  gaps : ∀ v, (∑ j, count (vector bk v) j) ≤ (sh.counts v).val

theorem row_fits (cap : Capacity bk) (v : Table sh (finCongr bk.count j))
    (a : table bk j v i = 1) :
    (prior (table bk j v) i + 1) * (4+p) ≤ (sh.cells (finCongr bk.count j) v).val := by
  have le := bound (table bk j v) i
  rw [a] at le
  exact (Nat.mul_le_mul_right _ le).trans (cap.rows j v)

theorem gap_fits (cap : Capacity bk) (v : Vector sh) (a : vector bk v j i = 1) :
    index (vector bk v) j i < (sh.counts v).val :=
  (fits _ a).trans_le (cap.gaps v)

end
end FormalProof4FHE.HasteBoots.WhirHonestDenseRanks
