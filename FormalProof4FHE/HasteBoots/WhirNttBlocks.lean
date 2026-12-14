module
public import FormalProof4FHE.HasteBoots.NativeGoldNttInverse

@[expose] public section
/-! Exact block updates for both virtual weight paths. A schedule lists
completed chunks. Updates read from the current buffer. -/
namespace FormalProof4FHE.HasteBoots.WhirNttBlocks
noncomputable section
open WhirGoldFour (K)
open WhirVirtualNTT (Slot block weights transpose)
open ConcreteNTTGoldTable (Table newTable)
open NativeGoldNttInverse (extension baseLanes extension_exact base_lanes_exact)

def read (xs : List K) (i : ℕ) := xs[i]?.getD 0

def write (n : ℕ) (t : Table) (base : Bool) (xs : List K) (b : ℕ) : List K :=
  let x := block n (read xs) b
  let y := if base then baseLanes t x else extension t x
  List.ofFn (fun i : Fin xs.length =>
    if i.val / 2^n = b then y ⟨i.val%2^n,Nat.mod_lt _ (by positivity)⟩ else xs[i.val])

theorem write_len (n : ℕ) (t : Table) (base : Bool) (xs : List K) (b : ℕ) :
    (write n t base xs b).length = xs.length := List.length_ofFn

variable {n : ℕ} {t : Table} (built : newTable n = .created t)

include built in
theorem write_block (base : Bool) (xs : List K) (b a : ℕ) (ha : 2^n*(a+1) ≤ xs.length) :
    block n (read (write n t base xs b)) a =
      if a = b then transpose t (block n (read xs) a) else block n (read xs) a := by
  funext j
  have pos : 0 < 2^n := by positivity
  have h : 2^n*a+j.val < xs.length := by rw [Nat.mul_add,mul_one] at ha; omega
  have len : 2^n*a+j.val < (write n t base xs b).length := by rw [write_len]; exact h
  rw [block,read,List.getElem?_eq_getElem len,Option.getD_some]
  simp only [write,List.getElem_ofFn,Nat.mul_add_div pos,Nat.div_eq_of_lt j.isLt,
    add_zero,Nat.mul_add_mod,Nat.mod_eq_of_lt j.isLt,base_lanes_exact built,
    extension_exact built,ite_self]
  by_cases eq : a = b
  · subst b
    simp
  · simp only [eq,ite_false,block,read,List.getElem?_eq_getElem h,Option.getD_some]

def execute (n : ℕ) (t : Table) (base : Bool) (xs : List K) (order : List ℕ) :=
  order.foldl (write n t base) xs

theorem execute_len (n : ℕ) (t : Table) (base : Bool) (xs : List K) (order : List ℕ) :
    (execute n t base xs order).length = xs.length := by
  induction order generalizing xs with
  | nil => rfl
  | cons b rest ih => exact (ih (write n t base xs b)).trans (write_len _ _ _ _ _)

include built in
theorem execute_block (base : Bool) (xs : List K) (order : List ℕ) (once : order.Nodup)
    (a : ℕ) (ha : 2^n*(a+1) ≤ xs.length) :
    block n (read (execute n t base xs order)) a =
      if a ∈ order then transpose t (block n (read xs) a) else block n (read xs) a := by
  induction order generalizing xs with
  | nil => simp [execute]
  | cons b rest ih =>
    obtain ⟨fresh,unique⟩ := List.nodup_cons.mp once
    rw [show execute n t base xs (b::rest) =
        execute n t base (write n t base xs b) rest from rfl,
      ih _ unique (by rw [write_len]; exact ha),write_block built _ _ _ _ ha]
    by_cases eq : a = b
    · subst b
      simp [fresh]
    · simp [eq]

include built in
theorem schedule (base : Bool) (xs : List K) (full : xs.length % 2^n = 0)
    (order : List ℕ) (perm : order.Perm (List.range (xs.length / 2^n))) :
    execute n t base xs order =
      List.ofFn (fun i : Fin xs.length => weights (some (2^n)) (read xs) i.val) := by
  apply List.ext_getElem (by rw [execute_len,List.length_ofFn])
  intro i hi hj
  have pos : 0 < 2^n := by positivity
  have bound : i < xs.length := by rwa [execute_len] at hi
  have len := Nat.mod_add_div xs.length (2^n)
  rw [full,zero_add] at len
  have inside : i / 2^n < xs.length / 2^n := by
    apply (Nat.div_lt_iff_lt_mul pos).mpr
    rw [Nat.mul_comm, len]
    exact bound
  have mem := perm.mem_iff.mpr (List.mem_range.mpr inside)
  have fits : 2^n*(i/2^n+1) ≤ xs.length :=
    (Nat.mul_le_mul_left _ inside).trans_eq len
  have h := execute_block built base xs order (perm.nodup_iff.mpr List.nodup_range) _ fits
  rw [ite_eq_left mem,← WhirVirtualNTT.at_block built] at h
  have eq := congrFun h ⟨i%2^n,Nat.mod_lt _ pos⟩
  simp only [block,Nat.div_add_mod] at eq
  rw [read,List.getElem?_eq_getElem hi,Option.getD_some] at eq
  rw [List.getElem_ofFn]
  exact eq

/-- The parallel backend may choose any order of disjoint whole chunks.
The sequential branch ignores this choice completely. -/
def dispatch (n : ℕ) (t : Table) (base : Bool) (xs : List K) (parallel : List ℕ) :=
  if xs.length % 2^n ≠ 0 then none
  else some (execute n t base xs
    (if xs.length ≥ 4096 then parallel else List.range (xs.length / 2^n)))

include built in
theorem dispatch_eq (base : Bool) (xs : List K) (parallel : List ℕ)
    (all : xs.length ≥ 4096 → parallel.Perm (List.range (xs.length / 2^n))) :
    dispatch n t base xs parallel =
      if xs.length % 2^n ≠ 0 then none
      else some (List.ofFn (fun i : Fin xs.length => weights (some (2^n)) (read xs) i.val)) := by
  unfold dispatch
  split
  · rfl
  · rename_i full
    have h := of_not_not full
    split
    · rename_i hp
      rw [schedule built base xs h _ (all hp)]
    · rw [schedule built base xs h _ (List.Perm.refl _)]

end
end FormalProof4FHE.HasteBoots.WhirNttBlocks
