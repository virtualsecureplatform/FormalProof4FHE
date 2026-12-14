module
public import FormalProof4FHE.HasteBoots.WhirBatchBridge

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirStageWeights
open WhirGoldFour (K basis)
open WhirOtp WhirAuxLinear
open NativeFields (Goldilocks)
open Finset
open scoped Classical
noncomputable section

def Fits (limit : ℕ) (ts : Terms) := ∀ e ∈ ts, e.1 < limit

def dense (ts : Terms) (i : ℕ) : K :=
  (ts.map fun t => if t.1 = i then t.2 else 0).sum

theorem eval_append (mem : Memory) (a b : Terms) :
    eval mem (a ++ b) = eval mem a + eval mem b := by simp [eval]

theorem fits_append {l : ℕ} {a b : Terms} (ha : Fits l a) (hb : Fits l b) :
    Fits l (a ++ b) := by
  intro t ht
  exact (List.mem_append.mp ht).elim (ha t) (hb t)

theorem fits_scaled {l : ℕ} {ts : Terms} (z : K) (h : Fits l ts) : Fits l (scaled z ts) := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  exact h y hy

theorem fits_block {l off : ℕ} (h : off+4 ≤ l) : Fits l (block off) := by
  intro x hx
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
  change off+i.val < l
  omega

theorem fits_joined {l n : ℕ} {ts : Fin n → Terms} (h : ∀ j, Fits l (ts j)) :
    Fits l (joined ts) := by
  intro x hx
  obtain ⟨ys,hy,mem⟩ := List.mem_flatten.mp hx
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hy
  exact h j x mem

theorem fits_le {a b : ℕ} {ts : Terms} (le : a ≤ b) (h : Fits a ts) : Fits b ts :=
  fun x hx => (h x hx).trans_le le

theorem outside {l i : ℕ} {ts : Terms} (h : Fits l ts) (ge : l ≤ i) : dense ts i = 0 := by
  unfold dense
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
  exact ite_eq_right ((h t ht).trans_le ge).ne

theorem dense_eval (mem : Memory) {ts : Terms} {l : ℕ} (fits : Fits l ts) :
    (∑ i ∈ range l, mem i • dense ts i) = eval mem ts := by
  induction ts with
  | nil => simp [dense,eval]
  | cons a ts ih =>
    have lt := fits a List.mem_cons_self
    have sub : Fits l ts := fun x hx => fits x (List.mem_cons_of_mem _ hx)
    simp only [dense,List.map_cons,List.sum_cons,smul_add,sum_add_distrib,eval] at ih ⊢
    rw [ih sub]
    congr 1
    rw [sum_eq_single_of_mem a.1 (mem_range.mpr lt)]
    · simp
    · intro i _ ne
      simp [Ne.symm ne]

/-- The four blind coordinates are assigned after the accumulations. -/
def install (ts : Terms) (off : ℕ) (i : ℕ) : K :=
  if off ≤ i ∧ i < off+4 then dense (block off) i else dense ts i

theorem lane (off : ℕ) (j : Fin 4) : dense (block off) (off+j.val) = basis j := by
  rw [dense,block,List.map_ofFn,List.sum_ofFn,sum_eq_single j]
  · simp
  · intro i _ ne
    simp [show i.val ≠ j.val from fun h => ne (Fin.ext h)]
  · simp

theorem install_eq {ts : Terms} {off : ℕ} (fits : Fits off ts) (i : ℕ) :
    install ts off i = dense (block off ++ ts) i := by
  have add (a b : Terms) : dense (a ++ b) i = dense a i + dense b i := by simp [dense]
  rw [install,add]
  split
  · rename_i h
    rw [outside fits h.1,add_zero]
  · rename_i h
    have zero : dense (block off) i = 0 := by
      unfold dense
      apply List.sum_eq_zero
      intro x hx
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ht
      exact ite_eq_right (show off + j.val ≠ i by omega)
    rw [zero,zero_add]

theorem install_eval (mem : Memory) {ts : Terms} {off l : ℕ}
    (fits : Fits off ts) (le : off+4 ≤ l) :
    (∑ i ∈ range l, mem i • install ts off i) = pad mem off + eval mem ts := by
  simp only [install_eq fits]
  rw [dense_eval mem (fits_append (fits_block le) (fits_le (by omega) fits)),eval_append,eval_block]

def tail := 106 * 4 + 64
def blind (i : Fin 4) := 2^15 - tail - (4-i.val)*4
def usable := blind 0

theorem layout (i : Fin 4) :
    usable = 32264 ∧ blind i = usable + 4*i.val ∧ blind i+4 ≤ 2^15-tail := by
  fin_cases i <;> decide +kernel

def packed {s : ℕ} (ts : Fin s → Terms) (g : K) :=
  joined fun i => scaled (g^i.val) (ts i)

theorem packed_eval {s : ℕ} (mem : Memory) (ts : Fin s → Terms) (g : K) :
    eval mem (packed ts g) = combine (fun i => eval mem (ts i)) g := by
  simp only [packed,combine,eval_joined,eval_scaled]

theorem folded_eval {s : ℕ} (mem : Memory) (ts : Fin (s+1) → Terms) (g : K) (i : Fin 4)
    (fit : ∀ j, Fits usable (ts j)) :
    (∑ j ∈ range (2^15), mem j • install (packed ts g) (blind i) j) =
      combine (Fin.cons (pad mem (blind i) + eval mem (ts 0))
        (fun j => eval mem (ts j.succ))) g := by
  obtain ⟨_,off,le⟩ := layout i
  have h : Fits (blind i) (packed ts g) := fits_le (by rw [off]; omega : usable ≤ blind i)
    (fits_joined (fun j => fits_scaled _ (fit j)))
  rw [install_eval mem h (by omega),packed_eval,head,combine,Fin.sum_univ_succ]
  simp only [Fin.val_zero,pow_zero,one_mul,Fin.val_succ,add_assoc]

structure Book (n : ℕ) where
  equations : Fin n → Equation
  j4Mask : ℕ
  j4Gate : ℕ

variable {n : ℕ}
def Book.bind (b : Book n) (aux gate : Memory) : Ledger n :=
  ⟨aux,gate,b.equations,b.j4Mask,b.j4Gate,blind 0,blind 3⟩

/-- The remaining columns of the two folded weight vectors. -/
structure End where
  y : K
  publicA : K
  publicB : K
  pieces : Fin 5 → Terms
  gateC : Terms
  sent : Fin 4 → K
  initial : K
  current : K
  rho : K
  eqRZ : K

def End.bind (t : End) (aux gate : Memory) : Terminal :=
  ⟨t.y,t.publicA,t.publicB,eval aux (t.pieces 0),eval aux (t.pieces 1),eval gate t.gateC,
    eval aux (t.pieces 2),eval aux (t.pieces 3),eval aux (t.pieces 4),
    t.sent,t.initial,t.current,t.rho,t.eqRZ⟩

structure Valid (b : Book n) (t : End) : Prop where
  aux : ∀ i, Fits usable (b.equations i).aux
  gate : ∀ i, Fits usable (b.equations i).gate
  j4a : b.j4Mask + 4 ≤ usable
  j4g : b.j4Gate + 4 ≤ usable
  pieces : ∀ j, Fits usable (t.pieces j)
  gateC : Fits usable t.gateC

def auxCols (b : Book n) (t : End) (z : K) : Fin 6 → Terms :=
  Fin.cons (scaled (-1) (block b.j4Mask) ++ (b.bind 0 0).auxTerms z) t.pieces

def gateCols (b : Book n) (t : End) (z : K) : Fin 2 → Terms :=
  Fin.cons (block b.j4Gate ++ (b.bind 0 0).gateTerms z) (fun _ => t.gateC)

theorem aux_eval (b : Book n) (t : End) (z g : K) (valid : Valid b t) (a c : Memory) :
    (∑ i ∈ range (2^15), a i • install (packed (auxCols b t z) g) (blind 0) i) =
      combine ((t.bind a c).actual0 (b.bind a c) z) g := by
  have fits : ∀ j, Fits usable (auxCols b t z j) := by
    refine Fin.cases ?_ (fun j => ?_)
    · rw [auxCols,Fin.cons_zero]
      exact fits_append (fits_scaled _ (fits_block valid.j4a))
        (fits_joined (fun i => fits_scaled _ (valid.aux i)))
    · rw [auxCols,Fin.cons_succ]
      exact valid.pieces j
  rw [folded_eval a _ _ _ fits]
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.cons_zero,auxCols,eval_append,eval_scaled,eval_block,
      Terminal.actual0,Ledger.auxValue,Ledger.auxTerms,Book.bind,Matrix.cons_val_zero,neg_one_mul,sub_eq_add_neg,
      add_assoc]
  · rw [Fin.cons_succ,auxCols,Fin.cons_succ]
    fin_cases j <;> rfl

theorem gate_eval (b : Book n) (t : End) (z g : K) (valid : Valid b t) (a c : Memory) :
    (∑ i ∈ range (2^15), c i • install (packed (gateCols b t z) g) (blind 3) i) =
      combine ((t.bind a c).actual3 (b.bind a c) z) g := by
  have fits : ∀ j, Fits usable (gateCols b t z j) := by
    refine Fin.cases ?_ (fun j => ?_)
    · rw [gateCols,Fin.cons_zero]
      exact fits_append (fits_block valid.j4g)
        (fits_joined (fun i => fits_scaled _ (valid.gate i)))
    · rw [gateCols,Fin.cons_succ]
      exact valid.gateC
  rw [folded_eval c _ _ _ fits]
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.cons_zero,gateCols,eval_append,eval_block,
      Terminal.actual3,Ledger.gateValue,Ledger.gateTerms,Book.bind,Matrix.cons_val_zero,add_assoc]
  · fin_cases j
    rfl

structure Other where
  br : ℕ → K
  ks : ℕ → K
  brClaim : K
  ksClaim : K
  cross : Fin 12 → K

def entry (diag : Fin 4 → K) (x : Fin 12 → K) (i j : Fin 4) :=
  if e : i = j then diag i else x ⟨3*i.val + if j.val < i.val then j.val else j.val-1,by split <;> omega⟩

def weights (b : Book n) (t : End) (o : Other) (z g : K) : Fin 4 → ℕ → K :=
  ![install (packed (auxCols b t z) g) (blind 0),o.br,o.ks,install (packed (gateCols b t z) g) (blind 3)]

def sent (b : Book n) (t : End) (o : Other) (z g : K) :=
  entry ![combine ((t.bind 0 0).claim0 (b.bind 0 0) z) g,o.brClaim,o.ksClaim,
    combine (t.bind 0 0).claim3 g] o.cross

def data (b : Book n) (t : End) (o : Other) (z g : K) : WhirBatchBridge.Data :=
  ⟨weights b t o z g,sent b t o z g⟩

def opened (b : Book n) (t : End) (o : Other) (z g : K) (mem : Fin 4 → Memory) : Cross :=
  WhirEtaBase.matrix 15 mem (weights b t o z g) (sent b t o z g)

theorem matrix_range (d : ℕ) (mem : Fin 4 → Memory) (w : Fin 4 → ℕ → K) (claims : Fin 4 → Fin 4 → K)
    (i j : Fin 4) : (WhirEtaBase.matrix d mem w claims).actual i j =
      ∑ l ∈ range (2^d), mem i l • w j l := Fin.sum_univ_eq_sum_range (fun l => mem i l • w j l) (2^d)

theorem bound (b : Book n) (t : End) (o : Other) (z g : K) (mem : Fin 4 → Memory)
    (valid : Valid b t) :
    (opened b t o z g mem).Bound (b.bind (mem 0) (mem 3)) (t.bind (mem 0) (mem 3)) z g := by
  unfold opened Cross.Bound
  rw [matrix_range,matrix_range]
  exact ⟨aux_eval _ _ _ _ valid _ _,rfl,gate_eval _ _ _ _ valid _ _,rfl⟩

end
end FormalProof4FHE.HasteBoots.WhirStageWeights
