module
public import FormalProof4FHE.HasteBoots.HayateRustPrime
public import FormalProof4FHE.HasteBoots.HayateReadProducts
public import FormalProof4FHE.HasteBoots.HayatePositions

@[expose] public section

/-!
# Consecutive verifier calls on the parent transcript

A series of calls reads a sequence of disjoint blocks. The name read
at any position sees exactly the public prefix of its own proof. The
same decomposition computes every return value of the Lean script.
-/
namespace FormalProof4FHE.HasteBoots.HayateRustSeries

open HayateScript (Script)
open HayateProfiles (Tape)
open HayatePositions (bind map)
open HayateCollect (sequence)
open HayatePackedMessages (Offset Posted)
open HayateHistory (Page)
open WhirMultiProof (Cache)
open InputIndexedOracle (Input)
open HayatePayload (parent)
open HayateHadamard (shape)
open HayateAtomic (V)
open HayateCubic (Pool)
open HayateBundles (Tuple)
open scoped Classical
noncomputable section

set_option maxRecDepth 20000
set_option maxHeartbeats 1200000

variable {m n d g t k r i : ℕ} {A B : Type} {l : List Bool} {f : Fin k → List A}

def flatten (f : Fin k → List A) := (List.ofFn f).flatten

theorem cons (f : Fin (k+1) → List A) :
    flatten f = f 0 ++ flatten (Fin.tail f) := by
  rw [flatten,List.ofFn_succ,List.flatten_cons]; rfl

theorem append (xs : List A) (f : Fin k → List A) :
    flatten (Fin.cons xs f : Fin (k+1) → List A) = xs ++ flatten f := by
  rw [cons,Fin.cons_zero]
  congr 2

theorem length (sizes : ∀ j, (f j).length = n) : (flatten f).length = k*n := by
  induction k with
  | zero => simp [flatten]
  | succ k ih =>
    rw [cons,List.length_append,sizes,ih (f := Fin.tail f) (fun j => sizes _),
      Nat.succ_mul,Nat.add_comm]

theorem mapped (f : Fin k → List A) (a : A → B) :
    (flatten f).map a = flatten (fun i => (f i).map a) := by
  simp only [flatten,List.map_flatten,List.map_ofFn,Function.comp_def]

theorem in_block (sizes : ∀ j, (f j).length = n) (j : Fin k)
    (lo : j.val*n ≤ i) (hi : i < (j.val+1)*n) :
    (flatten f)[i]? = (f j)[i-j.val*n]? := by
  induction k generalizing i with
  | zero => exact Fin.elim0 j
  | succ k ih =>
    rw [cons]
    cases j using Fin.cases with
    | zero =>
      simp only [Fin.val_zero,Nat.zero_mul,Nat.sub_zero]
      rw [List.getElem?_append_left (by simpa [sizes] using hi)]
    | succ j =>
      rw [Fin.val_succ,Nat.succ_mul] at lo ⊢
      rw [Fin.val_succ,Nat.succ_mul] at hi
      rw [List.getElem?_append_right (by rw [sizes];omega),sizes,
        ih (f := Fin.tail f) (fun j => sizes _) j (by omega) (by omega)]
      rw [Nat.sub_sub,Nat.add_comm n]
      rfl

theorem computation (program : Fin k → Script B l)
    (blocks : Fin k → List Tape) (sizes : ∀ j, (blocks j).length = l.length)
    (rest : List Tape) (j : Fin k) :
    ∃ suffix, (HayateCollect.sequence k program).run (flatten blocks ++ rest) j =
      (program j).run (blocks j ++ suffix) := by
  induction k with
  | zero => exact Fin.elim0 j
  | succ k ih =>
    erw [cons,List.append_assoc,HayateCollect.sequence,HayatePositions.bind,
      HayatePositions.map,← sizes 0,List.drop_left]
    cases j using Fin.cases with
    | zero =>
      rw [Fin.cons_zero]
      exact ⟨_,rfl⟩
    | succ j =>
      rw [Fin.cons_succ]
      exact ih (Fin.tail program) (Fin.tail blocks) (fun j => sizes j.succ) j
variable {db : Cache} {o : Offset} {xs ys : List Input}

def Read (db : Cache) (xs : List Input) (test : ℕ → Page → Prop) :=
  ∀ (i : ℕ) (a : Input), xs[i]? = some a →
    ∃ z, (HayateHistory.read a).read db = some z ∧ z.active = none ∧ test i z

theorem Read.pre {T : ℕ → Page → Prop}
    (before : Read db xs (fun _ _ => True)) (after : Read db ys T)
    (first : ∀ z, T 0 z) :
    Read db (xs ++ ys) (fun i z => T (i-xs.length) z) := by
  intro i a atIndex
  by_cases h : i < xs.length
  · rw [List.getElem?_append_left h] at atIndex
    obtain ⟨z,read,active,_⟩ := before _ _ atIndex
    exact ⟨z,read,active,by dsimp only;rw [Nat.sub_eq_zero_of_le h.le];exact first z⟩
  rw [List.getElem?_append_right (by omega)] at atIndex
  exact after _ _ atIndex

def Each (cost : ℕ) (f : Fin k → ℕ → Page → Prop) (i : ℕ) (z : Page) :=
  ∀ j : Fin k, j.val*cost ≤ i → i < (j.val+1)*cost → f j (i-j.val*cost) z

theorem grouped {f : Fin k → List Input} {test : Fin k → ℕ → Page → Prop}
    (sizes : ∀ j, (f j).length = n)
    (present : ∀ j, Read db (f j) (test j)) :
    Read db (flatten f) (Each n test) := by
  intro i a atIndex
  have lt := List.getElem?_eq_some_iff.mp atIndex
  have lt' := lt.choose
  rw [length sizes] at lt'
  have pos : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at lt')
  let j : Fin k := ⟨i/n,(Nat.div_lt_iff_lt_mul pos).mpr lt'⟩
  have lo : j.val*n ≤ i := Nat.div_mul_le_self i n
  have hi : i < (j.val+1)*n := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _)
  rw [in_block sizes j lo hi] at atIndex
  obtain ⟨z,read,active,ok⟩ := present j _ _ atIndex
  refine ⟨z,read,active,?_⟩
  intro u left right
  have same : u = j := Fin.ext (le_antisymm ((Nat.le_div_iff_mul_le pos).mpr left)
    (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul pos).mpr right)))
  rwa [same]

theorem shift_zero : o.shift n 0 = o := by simp [Offset.shift]

theorem shift_add : (o.shift n k).shift n m = o.shift n (k + m) := by
  simp [Offset.shift,Nat.mul_add,Nat.add_assoc]

def Present (o : Offset) (q : HayateZero.Proof (shape t) n) (i : ℕ) (z : Page) :=
  Posted (parent z) o q i

theorem absent (o : Offset) (q : HayateZero.Proof (shape t) n) (z : Page) :
    Present o q 0 z := by
  exact ⟨by intro;omega,by intro j;omega⟩

theorem each_zero (q : Fin k → HayateZero.Proof (shape t) n) (o : Offset) (z : Page) :
    Each (n+2) (fun j => Present (o.shift n j.val) (q j)) 0 z := by
  intro j _ _
  rw [Nat.zero_sub]
  exact absent _ _ _
variable {blocks : Fin 6 → List Tape}

theorem shared (p : Pool (Tuple r)) (q : HayateProducts.Proof r d n t g)
    (a : Tape) (sizes : ∀ j, (blocks j).length = n+2)
    (rest : List Tape) :
    let result := (q.play p).run ((a :: flatten blocks) ++ rest)
    result.tau = HayateCoins.vector 6 a ∧
    ∀ j, ∃ tail, result.rounds j =
      ((q.proofs j).play p (fun u => q.data.layer u (HayateCoins.vector 6 a j))).run
        (blocks j ++ tail) := by
  dsimp only
  erw [HayateProducts.Proof.play,HayatePositions.bind,HayatePositions.map,List.cons_append]
  refine ⟨rfl,?_⟩
  intro j
  exact computation (l := List.replicate (n+2) false)
    (fun i => (q.proofs i).play p (fun u => q.data.layer u (HayateCoins.vector 6 a i)))
    blocks (by intro i;rw [sizes,List.length_replicate]) rest j

theorem read_shared {blocks : Fin 6 → List Input} {a : Input}
    (q : HayateProducts.Proof r d n t g)
    (sizes : ∀ j, (blocks j).length = n+2)
    (first : Read db [a] (fun _ _ => True))
    (posted : ∀ j, Read db (blocks j) (Present (o.shift n j.val) (q.proofs j))) :
    Read db (a :: flatten blocks) (fun i z =>
      HayateReadProducts.common (parent z) o q.data i =
        some (HayateDelivered.shared q i)) := by
  have all := first.pre (grouped sizes posted) (each_zero q.proofs o)
  intro i x atIndex
  obtain ⟨z,read,active,ok⟩ := all i x atIndex
  exact ⟨z,read,active,(HayateReadProducts.shared _ _ _ _ _).mpr ⟨rfl,ok⟩⟩
end
end FormalProof4FHE.HasteBoots.HayateRustSeries
