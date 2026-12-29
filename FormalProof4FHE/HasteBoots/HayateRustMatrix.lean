module
public import FormalProof4FHE.HasteBoots.HayateRustSupport
public import FormalProof4FHE.HasteBoots.WhirVirtualNTT

@[expose] public section
/-!
# Evaluating packed queries at the sparse opening point

A query sees the low three bits as a lane. For a virtual transform the first
ten bits describe one polynomial. Computing that polynomial's transform once
on the low equality weights gives the same value as folding the coefficients
of the adjoint, even when a query occurs more than once.
-/
namespace FormalProof4FHE.HasteBoots.HayateRustMatrix

open HayateGoldSix (K)
open HayateBase (up)
open HayateAtomic (F)
open HayateDeferredOrder (Stages Stage)
open HayateDeferredWeights (pair point fetch unit view coefficient)
open HayateDeferredBytes (Question)
open HayateReadRows (Plan)
open HayateRustSupport (weight)
open HayateOpening (weights weights_even weights_odd dot_weights)
open MatrixFold (Cube)
open PackedSumcheckSubclaim (Query)
open NativeNTTRoots (goldilocksMain)
open FlatMatrixFold (index index_succ_val)
open WhirAuxLinear (combine)
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 24000

variable {r n m d : Nat} {p : Plan r} {pt : List K} {j : Nat}

theorem separated (lo hi : List K) (a b : Nat) (lt : a < 2^lo.length) :
    weights (lo ++ hi) (a + 2^lo.length*b) = weights lo a * weights hi b := by
  induction lo generalizing a with
  | nil =>
    have : a = 0 := by simpa using lt
    simp [this,weights]
  | cons x xs ih =>
    rw [List.length_cons,pow_succ'] at lt ⊢
    rw [List.cons_append,weights,weights,show (a+2*2^xs.length*b)/2 = a/2+2^xs.length*b by
      rw [mul_assoc];omega,show (a+2*2^xs.length*b)%2 = a%2 by rw [mul_assoc];omega,
      ih _ (by omega),mul_right_comm]

def address (n : Nat) : Fin (2^10) := ⟨n%1024,Nat.mod_lt _ (by decide)⟩
def node (j : Nat) : K := up (NTTButterfly.nodes 10 goldilocksMain (address j))
def transformed (lo : List K) (i : Nat) :=
  ∑ j : Fin 1024, weights lo j.val * node i ^ j.val

def word (d : Nat) (virt : Bool) (pt : List K) (a : Nat) :=
  ∑ i : Fin (2^d), weights pt i.val * up (fetch virt (unit d i.val) a)

theorem isolate (a : Nat) (bound : a < 2^d) (pt : List K) :
    word d false pt a = weights pt a := by
  rw [word,Finset.sum_eq_single (⟨a,bound⟩ : Fin (2^d))]
  · simp [fetch,HayateDeferredWeights.atWord,unit,bound,up]
  · intro i _ ne
    have : i.val ≠ a := fun eq => ne (Fin.ext eq)
    simp [fetch,HayateDeferredWeights.atWord,unit,bound,this,up]
  · simp

theorem word_ntt (a : Nat) (lo hi : List K)
    (length : lo.length = 10) (fits : ∀ j : Fin 1024, a/1024*1024+j.val < 2^d) :
    word d true (lo ++ hi) a = transformed lo a * weights hi (a/1024) := by
  change (∑ i : Fin (2^d), weights (lo ++ hi) i.val * up
    (∑ j : Fin 1024, HayateDeferredWeights.atWord (unit d i.val) (a/1024*1024+j.val) *
      NTTButterfly.nodes 10 goldilocksMain (address a) ^ j.val)) = _
  simp only [map_sum,map_mul,map_pow,Finset.mul_sum,transformed,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  let t : Fin (2^d) := ⟨a/1024*1024+j.val,fits j⟩
  rw [Finset.sum_eq_single t]
  · have eq : weights (lo ++ hi) t.val = weights lo j.val * weights hi (a/1024) := by
      have act := separated lo hi j.val (a/1024) (by rw [length];exact j.isLt)
      rw [length,mul_comm (2^10),add_comm] at act
      exact act
    rw [eq]
    simp [HayateDeferredWeights.atWord,unit,t,fits,node,up,mul_right_comm]
  · intro i _ ne
    have eq : i.val ≠ a/1024*1024+j.val := fun e => ne (Fin.ext e)
    simp [HayateDeferredWeights.atWord,unit,fits,eq,up]
  · simp
abbrev Column := Fin 8 → K
abbrev Data (m : Nat) := Cube m → Column
abbrev Mat := Bool → Matrix (Fin 8) (Fin 8) F

def cell (u : Mat) (a b : Column) : Column :=
  fun j => ∑ i, (a i * up (u false j i) + b i * up (u true j i))

def consume (u : Mat) (v : Data (m+1)) : Data m :=
  fun c => cell u (v (false,c)) (v (true,c))

def evaluate : {m : Nat} → Query F 8 m → Data m → Column
  | _,.nil,v => v ()
  | _,.cons u rest,v => evaluate rest (consume u v)

theorem accumulated {N : Nat} (q : Query F 8 m) (coeff : Fin N → K)
    (v : Fin N → HayateMatrix.Table m) (j : Fin 8) :
    (∑ i, coeff i * up (q.fold (v i) j)) =
      evaluate q (fun c k => ∑ i, coeff i * up (v i c k)) j := by
  induction q with
  | nil => rfl
  | @cons m u rest ih =>
    simp only [Query.fold,evaluate]
    rw [ih (fun i => MatrixFold.foldFirst u (v i))]
    refine congrArg (fun t => evaluate rest t j) ?_
    funext c k
    simp only [consume,cell,MatrixFold.foldFirst,Fintype.sum_bool,Pi.add_apply,
      Matrix.mulVec,dotProduct,map_add,map_sum,map_mul,Finset.mul_sum,
      Finset.sum_mul,Finset.sum_add_distrib,mul_add]
    rw [Finset.sum_comm,Finset.sum_comm (f := fun i l =>
      coeff i * (up (u false k l) * up (v i (false,c) l)))]
    rw [add_comm]
    apply congrArg₂ (· + ·)
    all_goals
      apply Finset.sum_congr rfl
      intro l _
      apply Finset.sum_congr rfl
      intro i _
      rw [← mul_assoc,mul_right_comm]

theorem coefficients (q : Question) (j : Fin 8) (virt : Bool) (pt : List K) (d m : Nat) :
    (∑ i : Fin (2^d), weights pt i.val * coefficient d m virt q j i.val) =
      evaluate (point q m 0)
        (fun c k => word d virt pt (8*(index m c).val + k.val)) j :=
  accumulated (point q m 0) (fun i : Fin (2^d) => weights pt i.val)
    (fun i => view d m virt (unit d i.val)) j

def laneBits (virt : Bool) := if virt then 10 else 3
def compact (virt : Bool) := if virt then 7 else 0
def seed (virt : Bool) (pt : List K) (i : Nat) :=
  if virt then transformed (pt.take 10) i else weights (pt.take 3) i

def table (n : Nat) (v : Nat → K) (xs : List K) (m : Nat) : Data m :=
  fun c k => v (8*((index m c).val%2^n)+k.val) * weights xs ((index m c).val/2^n)

theorem split_word (virt : Bool) (length : pt.length = d)
    (bound : laneBits virt ≤ d) (c : Cube (d-3)) (j : Fin 8) :
    word d virt pt (8*(index _ c).val+j.val) =
      table (compact virt) (seed virt pt) (pt.drop (laneBits virt)) (d-3) c j := by
  let a := (index (d-3) c).val
  have lim : a < 2^(d-3) := (index _ c).isLt
  have lt := j.isLt
  cases virt
  · change 3 ≤ d at bound
    have size : 2^d = 8*2^(d-3) := by
      conv => lhs; rw [← Nat.add_sub_of_le bound]
      rw [pow_add];rfl
    rw [isolate _ (by change 8*a+j.val < _;omega)]
    have sep := separated (pt.take 3) (pt.drop 3) j.val a
      (by rw [List.length_take,length,Nat.min_eq_left bound];exact j.isLt)
    rw [List.take_append_drop,List.length_take,length,Nat.min_eq_left bound,
      add_comm j.val] at sep
    simpa only [table,compact,seed,laneBits,Bool.false_eq_true,↓reduceIte,pow_zero,Nat.mod_one,
      Nat.mul_zero,Nat.zero_add,Nat.div_one] using! sep
  · change 10 ≤ d at bound
    have size : 2^(d-3) = 128*2^(d-10) := by
      conv => lhs; rw [show d-3 = 7+(d-10) by omega,pow_add]
      rfl
    have size' : 2^d = 1024*2^(d-10) := by
      conv => lhs; rw [show d = 10+(d-10) by omega,pow_add]
      rfl
    have eq := word_ntt (d := d) (8*a+j.val) (pt.take 10) (pt.drop 10)
      (by rw [List.length_take,length,Nat.min_eq_left bound]) (fun i => by omega)
    rw [List.take_append_drop] at eq
    change word d true pt (8*a+j.val) =
      transformed (pt.take 10) (8*(a%128)+j.val) * weights (pt.drop 10) (a/128)
    rw [eq,show (8*a+j.val)/1024 = a/128 by omega]
    have same : address (8*a+j.val) = address (8*(a%128)+j.val) := by
      apply Fin.ext; simp only [address];omega
    simp only [transformed,node,same]
theorem cell_scale (u : Mat) (a b : Column) (x : K) (j : Fin 8) :
    cell u (fun i => a i * x) (fun i => b i * x) j = cell u a b j * x := by
  rw [cell,cell,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [add_mul,mul_right_comm (a i),mul_right_comm (b i)]

def shrink (u : Mat) (v : Nat → K) (k : Nat) : Column :=
  cell u (fun i => v (8*(2*k)+i.val)) (fun i => v (8*(2*k+1)+i.val))

def reduce (u : Mat) (v : Nat → K) (a : K) : Column :=
  cell u (fun i => v i.val * (1-a)) (fun i => v i.val * a)

theorem low_index (k n : Nat) (b : Bool) :
    (2*k + (if b then 1 else 0)) / 2^(n+1) = k/2^n ∧
    (2*k + (if b then 1 else 0)) % 2^(n+1) =
      2*(k%2^n) + (if b then 1 else 0) := by
  let c := if b then 1 else 0
  have bound : c < 2 := by unfold c; split <;> decide
  have rem := Nat.mod_lt k (show 0 < 2^n by positivity)
  have eq := Nat.mod_add_div k (2^n)
  have div : 2*k+c = (2*(k%2^n)+c) + 2^(n+1)*(k/2^n) := by
    rw [pow_succ',mul_assoc];omega
  have lt : 2*(k%2^n)+c < 2^(n+1) := by rw [pow_succ'];omega
  change (2*k+c) / _ = _ ∧ (2*k+c) % _ = _
  rw [div,Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt lt,Nat.zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lt]
  exact ⟨rfl,rfl⟩

theorem low (u : Mat) (v t : Nat → K) (xs : List K)
    (h : ∀ i, i < 2^n → ∀ j : Fin 8, t (8*i+j.val) = shrink u v i j) :
    consume (m := m) u (table (n+1) v xs _) = table n t xs m := by
  funext c i
  rw [consume,table,h _ (Nat.mod_lt _ (by positivity)),shrink,← cell_scale]
  congr 1
  · funext j
    erw [table,index_succ_val,(low_index (index m c).val n false).1,
      (low_index (index m c).val n false).2]
    rfl
  · funext j
    erw [table,index_succ_val,(low_index (index m c).val n true).1,
      (low_index (index m c).val n true).2]
    rfl

theorem high (u : Mat) (v t : Nat → K) (x : K) (xs : List K)
    (h : ∀ j : Fin 8, t j.val = reduce u v x j) :
    consume (m := m) u (table 0 v (x::xs) _) = table 0 t xs m := by
  funext c i
  simp only [consume,table,pow_zero,Nat.mod_one,Nat.mul_zero,Nat.zero_add,Nat.div_one]
  rw [h,reduce,← cell_scale]
  congr 1
  · funext j
    erw [table,index_succ_val]
    simp only [Bool.false_eq_true,↓reduceIte,Nat.add_zero,pow_zero,Nat.mod_one,
      Nat.mul_zero,Nat.zero_add,Nat.div_one,weights_even]
    rw [mul_comm (weights xs _),mul_assoc]
  · funext j
    erw [table,index_succ_val]
    simp only [↓reduceIte,pow_zero,Nat.mod_one,Nat.mul_zero,Nat.zero_add,Nat.div_one,weights_odd]
    rw [mul_comm (weights xs _),mul_assoc]

theorem final (v : Nat → K) (q : Question) (i : Nat) :
    evaluate (point q 0 i) (table 0 v [] 0) = fun j => v j.val := by
  funext j
  simp only [point,evaluate,table,pow_zero,Nat.mod_one,Nat.mul_zero,Nat.zero_add,
    Nat.div_one,weights,show (index 0 ()).val = 0 by rfl,↓reduceIte,mul_one]
def response (d : Nat) (virt : Bool) (pt : List K) (q : Question) : Column :=
  evaluate (point q (d-3) 0)
    (table (compact virt) (seed virt pt) (pt.drop (laneBits virt)) (d-3))

def answer (d : Nat) (pt : List K) (s : Stage p) (j : Fin s.queries.length) : Column :=
  response d s.transform pt s.queries[j.val]

def total (d : Nat) (g : K) (pt : List K) (s : Stage p) (j : Fin s.queries.length) :=
  ∑ i : Fin 8, g^(j.val*8+i.val) * answer d pt s j i

theorem eval_response (q : Question) (virt : Bool) (i : Fin 8)
    (length : pt.length = d) (bound : laneBits virt ≤ d) :
    (∑ j : Fin (2^d), weights pt j.val * coefficient d (d-3) virt q i j.val) =
      response d virt pt q i := by
  rw [coefficients,response]
  refine congrArg (fun t => evaluate (point q (d-3) 0) t i) ?_
  exact funext fun c => funext (split_word virt length bound c)

theorem row_major (n : Nat) (f : Nat → K) :
    (∑ j : Fin (n*8), f j.val) = ∑ j : Fin n, ∑ i : Fin 8, f (j.val*8+i.val) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul,Fin.sum_univ_eq_sum_range f,Fin.sum_univ_castSucc,Finset.sum_range_add,
      ← Fin.sum_univ_eq_sum_range,ih]
    simp only [Fin.val_castSucc,Fin.val_last]
    rw [← Fin.sum_univ_eq_sum_range (fun i => f (n*8+i)) 8]

theorem stage (v : Stages p) (k : Fin v.length) (g : K) (length : pt.length = d)
    (bound : laneBits v[k.val].transform ≤ d) :
    weight v d g pt k = ∑ j, total d g pt v[k.val] j := by
  have e := dot_weights ((v.request d).compressed g) k pt
  rw [length] at e
  change WhirSharedSumcheck.dot _ _ _ = weight v d g pt k at e
  rw [← e,WhirSharedSumcheck.dot,← Fin.sum_univ_eq_sum_range]
  simp only [HayateDeferredPadding.weight,combine,Finset.sum_mul]
  rw [Finset.sum_comm]
  rw [row_major v[k.val].queries.length (fun z => ∑ i : Fin (2^d),
    g^z * v[k.val].weight d z i.val * weights pt i.val)]
  apply Finset.sum_congr rfl
  intro j _
  rw [total]
  apply Finset.sum_congr rfl
  intro i _
  rw [answer,← eval_response _ _ _ length bound,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [Stage.weight_slot _ _ j.val i _ (List.getElem?_eq_getElem j.isLt)]
  rw [mul_assoc,mul_comm _ (weights pt l.val)]
end
end FormalProof4FHE.HasteBoots.HayateRustMatrix
