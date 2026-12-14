module
public import FormalProof4FHE.HasteBoots.WhirSharedPath

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirFinalWeights
open WhirSharedSumcheck (fold folds update eqTerm fold_table suffix Shift State)
open WhirBooleanRows (table)
open WhirGoldFour (K)
noncomputable section

variable {F : Type} [Field F]

/-- First n iterations of the ascending write loop. -/
def overwrite (a : ℕ → F) (x : F) : ℕ → ℕ → F
  | 0 => a
  | n+1 =>
    let buf := overwrite a x n
    Function.update buf n (buf (2*n) + x * (buf (2*n+1) - buf (2*n)))

theorem in_place (a : ℕ → F) (x : F) (n j : ℕ) :
    overwrite a x n j = if j < n then fold a x j else a j := by
  induction n generalizing j with
  | zero => simp [overwrite]
  | succ n ih =>
    rw [overwrite]
    by_cases eq : j = n
    · subst j
      simp only [Function.update_self,ih,ite_eq_right (by omega : ¬ 2*n < n),
        ite_eq_right (by omega : ¬ 2*n+1 < n),ite_eq_left (Nat.lt_succ_self n),fold]
    · rw [Function.update_of_ne eq,ih]
      simp only [show j < n+1 ↔ j < n by omega]

def compact : List F → ℕ → (ℕ → F) → ℕ → F
  | [], _, a => a
  | x::xs, n, a => compact xs (n/2) (overwrite a x (n/2))

theorem compact_eq (xs : List F) (d : ℕ) (a : ℕ → F) :
    ∀ i < 2^d, compact xs (2^(d+xs.length)) a i = folds xs a i := by
  induction xs generalizing a with
  | nil => intro i _; rfl
  | cons x xs ih =>
    intro i hi
    rw [compact,List.length_cons,← Nat.add_assoc,pow_succ,Nat.mul_div_cancel _ (by decide),ih _ i hi,folds]
    have same (ys : List F) (b c : ℕ → F)
        (h : ∀ j < 2^(d+ys.length), b j = c j) : folds ys b i = folds ys c i := by
      induction ys generalizing b c with
      | nil => exact h i (by simpa using hi)
      | cons y ys rec =>
        apply rec
        intro j hj
        rw [List.length_cons,← Nat.add_assoc,pow_succ] at h
        unfold fold
        rw [h _ (by omega),h _ (by omega)]
    exact same _ _ _ fun j hj => by rw [in_place,ite_eq_left hj]

/-- Reverse traversal of z, z², z⁴, ... doubles the buffer at each step. -/
def expand : ℕ → F → F → ℕ → F
  | 0, _, s, _ => s
  | d+1, z, s, j => expand d (z*z) s (j/2) * (if j%2 = 0 then 1-z else z)

theorem expanded (d : ℕ) (z s : F) (j : ℕ) (lt : j < 2^d) :
    expand d z s j = s * table z d j := by
  induction d generalizing z j with
  | zero => simp [expand,table]
  | succ d ih =>
    rw [pow_succ] at lt
    have small : j/2 < 2^d := by omega
    rw [expand,ih _ _ small]
    split
    · have h := fold_table d z (0:F) (j/2) small
      simp only [fold,zero_mul,add_zero,eqTerm,sub_zero,mul_zero,mul_one] at h
      rw [show 2*(j/2) = j by omega] at h
      rw [h]
      ring
    · have h := fold_table d z (1:F) (j/2) small
      simp only [fold,one_mul,eqTerm,sub_self,mul_zero,mul_one,zero_add] at h
      rw [show 2*(j/2)+1 = j by omega] at h
      linear_combination -s * h

def propagate : List F → F → F → ℕ → ℕ → F
  | [], z, scale, d, i => expand d z scale i
  | x::xs, z, scale, d, i => propagate xs (z*z) (scale*eqTerm z x) d i

theorem propagate_eq (xs : List F) (z scale : F) (d i : ℕ) (lt : i < 2^d) :
    propagate xs z scale d i = update xs z scale d i := by
  induction xs generalizing z scale with
  | nil => exact expanded d z scale i lt
  | cons x xs ih => exact ih _ _

def accumulate (xs : List F) (d i : ℕ) (g : F) : List F → F → F → F
  | [], _, out => out
  | z::zs, power, out => accumulate xs d i g zs (power*g) (out + propagate xs z power d i)

def addPoints (d : ℕ) (g : F) : List F → F → (ℕ → F) → ℕ → F
  | [], _, w => w
  | z::zs, power, w => addPoints d g zs (power*g) (fun i => w i + power * table z d i)

theorem transport (xs : List F) (d i : ℕ) (lt : i < 2^d) (g : F) (zs : List F) (power : F)
    (w : ℕ → F) :
    folds xs (addPoints (d+xs.length) g zs power w) i =
      accumulate xs d i g zs power (folds xs w i) := by
  induction zs generalizing power w with
  | nil => rfl
  | cons z zs ih =>
    rw [addPoints,ih,suffix xs d w z power i lt,accumulate,propagate_eq xs z power d i lt]

theorem points_sum {n : ℕ} (d : ℕ) (g : F) (zs : Fin n → F) (p : F) (w : ℕ → F) (j : ℕ) :
    addPoints d g (List.ofFn zs) p w j =
      w j + ∑ i, (p*g^i.val) * table (zs i) d j := by
  induction n generalizing p w with
  | zero => simp [addPoints]
  | succ n ih =>
    rw [List.ofFn_succ,addPoints,ih,Fin.sum_univ_succ]
    simp only [Fin.val_zero,pow_zero,mul_one,Fin.val_succ,pow_succ',mul_assoc,add_assoc]

theorem joined (xs ys : List F) (w : ℕ → F) : folds (xs ++ ys) w = folds ys (folds xs w) := by
  induction xs generalizing w with
  | nil => rfl
  | cons x xs ih => exact ih _

structure Saved (F : Type) where
  points : List F
  gamma : F

def Saved.apply (c : Saved F) (d : ℕ) (w : ℕ → F) :=
  addPoints d c.gamma c.points c.gamma w

def Saved.add (c : Saved F) (xs : List F) (i : ℕ) (out : F) :=
  accumulate xs 6 i c.gamma c.points c.gamma out

def save (c : Shift) (gamma : K) : Saved K := ⟨List.ofFn c.point,gamma⟩

theorem next (c : Shift) (gamma : K) :
    (c.next gamma).weight = (save c gamma).apply c.vars c.base.weight := by
  funext j
  simp only [Shift.next,Shift.weights,save,Saved.apply,points_sum,pow_succ']

def rebuild (all : List F) (w : ℕ → F) (a b c : Saved F) (i : ℕ) :=
  let start := compact all (2^15) w i
  let first := a.add (all.drop 2) i start
  let second := b.add (all.drop 5) i first
  c.add (all.drop 8) i second

def sequential (x y z t : List F) (w : ℕ → F) (a b c : Saved F) :=
  let first := a.apply 13 (folds x w)
  let second := b.apply 10 (folds y first)
  let third := c.apply 7 (folds z second)
  folds t third

theorem carry (c : Saved F) (xs : List F) (w : ℕ → F) (i d : ℕ)
    (lt : i < 2^6) (len : d = 6+xs.length) :
    folds xs (c.apply d w) i = c.add xs i (folds xs w i) := by
  subst d
  exact transport xs 6 i lt c.gamma c.points c.gamma w

theorem reconstruction (x y z t : List F) (w : ℕ → F) (a b c : Saved F)
    (hx : x.length = 2) (hy : y.length = 3) (hz : z.length = 3) (ht : t.length = 1)
    (i : ℕ) (lt : i < 2^6) :
    sequential x y z t w a b c i = rebuild (x ++ y ++ z ++ t) w a b c i := by
  have l1 : (x ++ y).length = 5 := by simp [hx,hy]
  have l2 : (x ++ y ++ z).length = 8 := by rw [List.length_append,l1,hz]
  have l3 : 15 = 6 + (x ++ y ++ z ++ t).length := by rw [List.length_append,l2,ht]
  have d2 : (x ++ y ++ z ++ t).drop 2 = y ++ z ++ t := by
    rw [List.append_assoc,List.append_assoc,← hx,List.drop_left,List.append_assoc]
  have d5 : (x ++ y ++ z ++ t).drop 5 = z ++ t := by
    rw [List.append_assoc,← l1,List.drop_left]
  have d8 : (x ++ y ++ z ++ t).drop 8 = t := by rw [← l2,List.drop_left]
  unfold sequential rebuild
  dsimp only
  rw [d2,d5,d8,l3,compact_eq _ _ _ i lt,carry c t _ i 7 lt (by omega),
    ← joined,carry b (z ++ t) _ i 10 lt (by simp [hz,ht]),
    ← joined,List.append_assoc,carry a (y ++ (z ++ t)) _ i 13 lt (by simp [hy,hz,ht])]
  simp only [joined,List.append_assoc]

def lhs (w target : ℕ → F) := ∑ i ∈ Finset.range 64, target i * w i

theorem accepted (x y z t : List K) (w target : ℕ → K) (a b c : Saved K)
    (hx : x.length = 2) (hy : y.length = 3) (hz : z.length = 3) (ht : t.length = 1)
    (e : State K) (weight : e.weight = sequential x y z t w a b c) (size : e.size = 2^6)
    (check : lhs (rebuild (x ++ y ++ z ++ t) w a b c) target = e.sigma) :
    (WhirOodBinding.put e target).Correct := by
  change WhirSharedSumcheck.dot e.size target e.weight = e.sigma
  rw [← check,WhirSharedSumcheck.dot,size,weight,lhs]
  exact Finset.sum_congr rfl fun i hi => congrArg (target i * ·)
    (reconstruction x y z t w a b c hx hy hz ht i (Finset.mem_range.mp hi))

end
end FormalProof4FHE.HasteBoots.WhirFinalWeights
