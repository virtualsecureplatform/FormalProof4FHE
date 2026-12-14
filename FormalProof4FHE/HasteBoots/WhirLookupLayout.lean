module
public import FormalProof4FHE.HasteBoots.WhirLookupRetry

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirLookupLayout
open WhirLookupRetry (Rows)
open NativeFields (Goldilocks)
open scoped Classical
noncomputable section

structure Key where
  reps : ℕ
  table : List (List Goldilocks)

def insertKey (acc : List Key) (x : Key) := if x ∈ acc then acc else acc ++ [x]

variable (xs : List Key)
def unique := xs.foldl insertKey []

theorem folded (acc : List Key) (x : Key) :
    x ∈ xs.foldl insertKey acc ↔ x ∈ acc ∨ x ∈ xs := by
  induction xs generalizing acc with
  | nil => simp
  | cons a xs ih =>
    rw [List.foldl_cons,ih,insertKey]
    by_cases h : a ∈ acc
    · rw [ite_eq_left h,List.mem_cons]
      grind
    simp only [h,ite_false,List.mem_append,List.not_mem_nil,or_false,List.mem_cons,or_assoc]

theorem distinct : (unique xs).Nodup := by
  suffices ∀ acc : List Key, acc.Nodup → (xs.foldl insertKey acc).Nodup from this [] (by simp)
  induction xs with
  | nil => exact fun _ h => h
  | cons a xs ih =>
    intro acc ha
    rw [List.foldl_cons]
    apply ih
    unfold insertKey
    split
    · exact ha
    next h =>
      simp [List.nodup_append,ha]
      rintro x hx rfl
      exact h hx

abbrev Rep := Fin (unique xs).length
abbrev Req := Fin xs.length

theorem member (i : Req xs) : xs.get i ∈ unique xs :=
  (folded xs [] _).mpr (.inr (List.get_mem xs i))

def rep (i : Req xs) : Rep xs :=
  ⟨(unique xs).idxOf (xs.get i), List.idxOf_lt_length_of_mem (member xs i)⟩

theorem matched (i : Req xs) : (unique xs).get (rep xs i) = xs.get i := by
  exact List.getElem_idxOf (List.idxOf_lt_length_of_mem (member xs i))

def repetitions (g : Rep xs) := ((unique xs).get g).reps
def requests (i : Req xs) := (xs.get i).reps
def heights (g : Rep xs) := ((unique xs).get g).table.length
def length := ∑ g, heights xs g
abbrev count := ∑ g, repetitions xs g
abbrev slots := ∑ i, requests xs i

def baseAt {m : ℕ} (sizes : Fin m → ℕ) (g : Fin m) :=
  ∑ i : Fin g.val, sizes (Fin.castLE g.isLt.le i)

theorem within {m : ℕ} (sizes : Fin m → ℕ) (g : Fin m) :
    baseAt sizes g + sizes g ≤ ∑ i, sizes i := by
  let f := fun i : Fin (g.val+1) => sizes (Fin.castLE g.isLt i)
  have eq : baseAt sizes g + sizes g = ∑ i, f i := by
    rw [Fin.sum_univ_castSucc]
    rfl
  rw [eq]
  exact Finset.sum_le_sum_of_injOn (Fin.castLE g.isLt)
    (fun _ _ _ _ h => Fin.ext (congrArg (@Fin.val m) h)) (Finset.subset_univ _)
    (fun _ _ => le_rfl) (fun _ _ _ => Nat.zero_le _)

def rows (j : Fin (count xs)) : Rows (length xs) :=
  let g := (finSigmaFinEquiv (n := repetitions xs) |>.symm j).1
  ⟨baseAt (heights xs) g, heights xs g, within _ g,((unique xs).get g).table.get⟩

def repeatIndex (i : Req xs) (r : Fin (requests xs i)) : Fin (repetitions xs (rep xs i)) :=
  ⟨r.val,by rw [repetitions,matched]; exact r.isLt⟩

def assignment (i : Fin (slots xs)) : Fin (count xs) :=
  let p := (finSigmaFinEquiv (n := requests xs)).symm i
  finSigmaFinEquiv (n := repetitions xs) ⟨rep xs p.1, repeatIndex xs p.1 p.2⟩

theorem unpack {m : ℕ} (a : Fin m → ℕ) (p : Σ i, Fin (a i)) :
    (finSigmaFinEquiv (n := a)).symm (finSigmaFinEquiv (n := a) p) = p :=
  Equiv.symm_apply_apply _ _

theorem assigned (i : Req xs) (r : Fin (requests xs i)) :
    (assignment xs (finSigmaFinEquiv (n := requests xs) ⟨i,r⟩)).val =
      baseAt (repetitions xs) (rep xs i) + r.val := by
  unfold assignment
  rw [unpack (requests xs) ⟨i,r⟩,finSigmaFinEquiv_apply]
  rfl

theorem shared (i j : Req xs) :
    rep xs i = rep xs j ↔ xs.get i = xs.get j := by
  constructor
  · intro eq
    rw [← matched xs i,← matched xs j,eq]
  · intro eq
    apply Fin.ext
    simp only [rep,eq]

theorem table (i : Req xs) (r : Fin (requests xs i)) :
    let d := rows xs (assignment xs (finSigmaFinEquiv (n := requests xs) ⟨i,r⟩))
    d.start = baseAt (heights xs) (rep xs i) ∧ List.ofFn d.data = (xs.get i).table := by
  dsimp only [rows,assignment]
  rw [unpack (requests xs) ⟨i,r⟩,unpack (repetitions xs)]
  refine ⟨rfl,?_⟩
  exact (List.ofFn_get _).trans (congrArg Key.table (matched xs i))
end
end FormalProof4FHE.HasteBoots.WhirLookupLayout
