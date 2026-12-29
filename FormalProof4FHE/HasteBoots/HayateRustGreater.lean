module
public import FormalProof4FHE.HasteBoots.HayateRustDigit
public import FormalProof4FHE.HasteBoots.HayatePrefixProduct

@[expose] public section
/-!
# V17 prefix queries

For each row of the virtual accumulator the lower rounds contribute to
the public initial value. A strict comparison decomposes by the highest
bit where the round and row differ. The queries keep the original
order of matrix multiplication, even when the matrices do not commute.
-/
namespace FormalProof4FHE.HasteBoots.HayateRustGreater

open HayateAtomic (V F)
open HayateMatrix (Table Point)
open HayateRustCyclic (Half Mat)
open AccumulatorPackedQueries (whole whole_fold coordinate fold_add fold_zero)
open PackedSumcheckSubclaim (Query)
open FlatMatrixFold (index index_succ_val)
open MatrixFold (Cube foldFirst)
open scoped Classical Matrix
noncomputable section
set_option maxHeartbeats 300000
set_option maxRecDepth 16000

variable {n : ℕ}

def below (p : Half) : Half := fun _ => p false + p true
def pivot (p : Half) : Half := fun b => if b then 0 else p true

def greater : {n : ℕ} → Point n → List (Point n)
  | _, .nil => []
  | _, .cons p q => .cons (pivot p) q :: (greater q).map (.cons (below p))

def total : (n : ℕ) → Point n
  | 0 => .nil
  | n+1 => .cons (fun _ => 1) (total n)

def prior (a : Table n) (j : Cube n) : V :=
  ∑ l : Cube n, if (index n l).val < (index n j).val then a l else 0

def combine (a : Table (n+1)) (j : Cube n) : V := a (true,j) + a (false,j)
theorem prior_rows (a : Table (n+1)) (j : Cube n) :
    prior a (false,j) = prior (combine a) j ∧
    prior a (true,j) = prior (combine a) j + a (false,j) := by
  have expand (b : Bool) : prior a (b,j) =
      ∑ i : Cube n, ((if (index (n+1) (true,i)).val < (index (n+1) (b,j)).val then a (true,i) else 0) +
       (if (index (n+1) (false,i)).val < (index (n+1) (b,j)).val then a (false,i) else 0)) := by
    unfold prior
    erw [Fintype.sum_prod_type,Fintype.sum_bool,Finset.sum_add_distrib]
  rw [expand,expand]
  constructor
  · unfold prior
    apply Finset.sum_congr rfl
    intro i _
    simp only [index_succ_val,Bool.false_eq_true,↓reduceIte]
    by_cases h : (index n i).val < (index n j).val
    · rw [ite_eq_left (by omega),ite_eq_left (by omega),ite_eq_left h];rfl
    rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right h,add_zero]
  have add : a (false,j) = ∑ i : Cube n, if i = j then a (false,i) else 0 := by simp
  unfold prior
  rw [add,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [index_succ_val,Bool.false_eq_true,↓reduceIte]
  by_cases h : i = j
  · subst i
    rw [ite_eq_right (by omega),ite_eq_left (by omega),ite_eq_right (by omega),ite_eq_left rfl]
  have ne : (index n i).val ≠ (index n j).val := fun eq =>
    h ((index n).injective (Fin.ext eq))
  simp only [ite_eq_right h,add_zero]
  by_cases lt : (index n i).val < (index n j).val
  · rw [ite_eq_left (by omega),ite_eq_left (by omega),ite_eq_left lt];rfl
  rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right lt,add_zero]
theorem fold_rows (p : Half) (a : Table (n+1)) :
    foldFirst p (prior a) = foldFirst (pivot p) a + prior (foldFirst (below p) a) := by
  funext j
  simp only [foldFirst,Fintype.sum_bool,Pi.add_apply,(prior_rows a j).1,(prior_rows a j).2,
    pivot,Bool.false_eq_true,↓reduceIte,Matrix.zero_mulVec,zero_add,Matrix.mulVec_add]
  have folded : foldFirst (below p) a = (fun x => (p false + p true) *ᵥ a (true,x) +
      (p false + p true) *ᵥ a (false,x)) := by
    funext x
    rw [foldFirst,Fintype.sum_bool]
    rfl
  have eq : prior (fun x => (p false + p true) *ᵥ a (true,x) +
        (p false + p true) *ᵥ a (false,x)) j =
      (p false + p true) *ᵥ prior (combine a) j := by
    rw [prior,prior,Matrix.mulVec_sum]
    apply Finset.sum_congr rfl
    intro i _
    split
    · rw [combine,Matrix.mulVec_add]
    rw [Matrix.mulVec_zero]
  rw [folded,eq,Matrix.add_mulVec]
  abel

theorem greater_fold (q : Point n) (a : Table n) :
    ((greater q).map (fun t => t.fold a)).sum = q.fold (prior a) := by
  induction q with
  | nil =>
    simp only [greater,Query.fold,prior,List.map_nil,List.sum_nil]
    symm
    apply Finset.sum_eq_zero
    intro i _
    rw [show i = () from Subsingleton.elim (α := Unit) _ _,ite_eq_right (Nat.lt_irrefl _)]
  | cons p q ih =>
    simp only [greater,Query.fold,List.map_cons,List.sum_cons,List.map_map,Function.comp_def]
    rw [fold_rows,ih]
    exact (fold_add q _ _).symm

theorem total_fold (a : Table n) :
    (total n).fold a = ∑ i, a i := by
  induction n with
  | zero =>
    symm
    let : Unique (Cube 0) := inferInstanceAs (Unique Unit)
    exact Fintype.sum_unique (f := a)
  | succ n ih =>
    rw [total,Query.fold,ih]
    simp only [foldFirst,Fintype.sum_bool,Matrix.one_mulVec,Finset.sum_add_distrib]
    erw [Fintype.sum_prod_type,Fintype.sum_bool]
def points (c : Point 7) (q : Point 10) (h : Half) :=
  (greater q).map (fun t => whole c t h)

theorem prior_fold (c : Point 7) (q : Point 10) (h : Half) (a : Table 18) :
    ((points c q h).map (fun t => t.fold a)).sum =
      h false *ᵥ q.fold (prior (fun j => c.fold (fun x => a (coordinate x j false)))) +
      h true *ᵥ q.fold (prior (fun j => c.fold (fun x => a (coordinate x j true)))) := by
  simp only [points,List.map_map,Function.comp_def,whole_fold]
  rw [AccumulatorPackedQueries.sum_mix,greater_fold,greater_fold]

theorem greater_length (q : Point n) : (greater q).length = n := by
  induction q with
  | nil => rfl
  | cons p q ih => rw [greater,List.length_cons,List.length_map,ih]

theorem total_list : (total n).toList = List.replicate n (fun _ => 1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total,Query.toList,List.replicate_succ,ih]
def branches (h : Half) (pre : List Half) : List Half → List (List Half)
  | [] => []
  | p :: qs => (pre ++ (pivot p :: qs ++ [h])) :: branches h (pre ++ [below p]) qs

theorem branches_eq (q : Point n) (h : Half) (pre : List Half) :
    branches h pre q.toList =
    (greater q).map (fun row => pre ++ (row.toList ++ [h])) := by
  induction q generalizing pre with
  | nil => rfl
  | cons p q ih =>
    simp only [Query.toList,branches,greater,List.map_cons,List.map_map,
      Function.comp_def,ih,List.append_assoc,List.nil_append,List.cons_append]

theorem query_list (c : Point 7) (q : Point 10) (h : Half) :
    (points c q h).map Query.toList = branches h c.toList q.toList := by
  simp only [points,List.map_map,Function.comp_def,AccumulatorPackedQueries.whole_toList,branches_eq]
end
end FormalProof4FHE.HasteBoots.HayateRustGreater
