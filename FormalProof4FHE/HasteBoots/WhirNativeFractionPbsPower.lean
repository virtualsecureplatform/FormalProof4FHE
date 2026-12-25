module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionGateTraffic

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionPbsPower

open WhirGoldFour (K)
noncomputable section

variable {n : ℕ} (z : K)
def poly : List K → K
  | [] => 0
  | a::l => a + z * poly l

theorem poly_append (xs ys : List K) :
    poly z (xs ++ ys) = poly z xs + z^xs.length * poly z ys := by
  induction xs with
  | nil => simp [poly]
  | cons x xs ih =>
    simp only [List.cons_append,List.length_cons,poly,ih,pow_succ]
    ring

theorem poly_ofFn (f : Fin n → K) :
    poly z (List.ofFn f) = ∑ i, z^i.val * f i := by
  induction n with
  | zero => simp [poly]
  | succ n ih =>
    rw [List.ofFn_succ,poly,ih,Fin.sum_univ_succ,Finset.mul_sum]
    simp only [Fin.val_zero,pow_zero,one_mul,Fin.val_succ,pow_succ',mul_assoc]

theorem poly_get (xs : List K) :
    poly z xs = ∑ i : Fin xs.length, z^i.val * xs[i.val] := by
  simpa using poly_ofFn z xs.get

def geo (n : ℕ) : K := ∑ i ∈ Finset.range n, z^i

theorem geo_succ (n : ℕ) : geo z (n+1) = geo z n + z^n := Finset.sum_range_succ _ _

theorem flat (k : K) : poly z (List.ofFn (fun _ : Fin n => k)) = geo z n * k := by
  rw [poly_ofFn,← Finset.sum_mul,geo]
  exact congrArg (· * k) (Fin.sum_univ_eq_sum_range (fun i => z^i) n)

/-- Output addresses receiving a negative sign under a negacyclic rotation. -/
def negative (n e i : ℕ) := if e < n then i < e else e-n ≤ i

instance (n e i : ℕ) : Decidable (negative n e i) := by unfold negative; split <;> infer_instance

def segment (n e : ℕ) := if e < n then geo z e else geo z n - geo z (e-n)

theorem before (k : ℕ) (hk : k ≤ n) :
    ∑ i ∈ Finset.range n, (if i < k then z^i else 0) = geo z k := by
  rw [← Finset.sum_filter]
  have eq : (Finset.range n).filter (· < k) = Finset.range k := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_range]
    omega
  rw [eq,geo]

theorem segment_eq (e : ℕ) (he : e < 2*n) :
    ∑ i : Fin n, (if negative n e i.val then z^i.val else 0) = segment z n e := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if negative n e i then z^i else 0),segment]
  split
  next h =>
    simp only [negative,ite_eq_left h]
    exact before _ _ h.le
  next h =>
    have neg (i : ℕ) : (if negative n e i then z^i else 0) =
        z^i - (if i < e-n then z^i else 0) := by
      simp only [negative,ite_eq_right h]
      split_ifs <;> first | omega | ring
    simp only [neg,Finset.sum_sub_distrib,before z (e-n) (by omega : e-n ≤ n)]
    rfl

theorem cut (k : K) (e : ℕ) (he : e < 2*n) :
    poly z (List.ofFn (fun i : Fin n => if negative n e i.val then k else 0)) =
      segment z n e * k := by
  rw [poly_ofFn,← segment_eq z e he,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  split <;> simp

/-- The unique source of a negacyclic output has index (i-e) mod n. -/
def sourceAt (e : ℕ) (i : Fin n) : Fin n :=
  ⟨if e < n then (if i.val < e then i.val + n - e else i.val - e)
    else if i.val < e-n then i.val + 2*n - e else i.val + n - e,
    by split_ifs <;> omega⟩

theorem signs (e : ℕ) (he : e < 2*n) (i j : Fin n) (v : K) :
    let t := (j.val + e) % (2*n)
    (if t < n then if i.val = t then v else 0
      else if i.val + n = t then -v else 0) =
    if j = sourceAt e i then if negative n e i.val then -v else v else 0 := by
  dsimp only
  have eq : (j.val + e) % (2*n) =
      if j.val + e < 2*n then j.val + e else j.val + e - 2*n := by
    split
    next lt => exact Nat.mod_eq_of_lt lt
    next ge => rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
  rw [eq]
  simp only [Fin.ext_iff,sourceAt,negative]
  split_ifs <;> first | rfl | omega

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionPbsPower
