module
public import FormalProof4FHE.HasteBoots.WhirLiftPhysical

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirGkrRewind
open WhirGoldFour (K)
open WhirOtp (Memory pad)
open WhirGateCubic (Vec equality Low cut)
open WhirGateMask (Cube point)
open WhirGateLayout (maskValue ew Round)
open WhirGateSteps (badZ line horner)
open WhirLookupRegistration (Setup)
open WhirTopFraction (Row)
open WhirGkrLayout (Chain Index child Checks claim eqValue maskBase)
open WhirGkrLayer (Endpoints folded cross weightP weightQ)
open WhirGkrTerminal (inputs coordinates firstBit secondBit)
open WhirAuxBuilder (unmask)
open ExtensionQuery (evaluate)
open Finset
open scoped Classical
noncomputable section

variable {k n m : ℕ} {s : Setup}

def bits (k : ℕ) : MatrixFold.Cube k ≃ Cube k :=
  (PackedEqualityCube.bits k).trans (Equiv.piCongrRight fun _ => finTwoEquiv)

theorem weights (x : Vec k) (u : MatrixFold.Cube k) :
    PackedEqualityCube.weight x u = equality x (point (bits k u)) := by
  rw [PackedEqualityCube.weight,PackedZeroEquality.equality_prod,equality]
  apply prod_congr rfl
  intro i _
  change _ = (1-x i)*(1-(if finTwoEquiv (PackedEqualityCube.bits k u i) then 1 else 0)) +
    x i*(if finTwoEquiv (PackedEqualityCube.bits k u i) then 1 else 0)
  generalize PackedEqualityCube.bits k u i = b
  fin_cases b <;> simp [finTwoEquiv]

abbrev Table (k : ℕ) := MatrixFold.Cube k → K
theorem expand (x : Vec k) (t : Table k) :
    evaluate k x t = ∑ b : Cube k, equality x (point b) * t ((bits k).symm b) := by
  rw [ExtensionQuery.evaluate_eq_sum,← Equiv.sum_comp (bits k)]
  simp only [weights,Equiv.symm_apply_apply]

theorem select (b : Cube k) (t : Table k) :
    evaluate k (point b) t = t ((bits k).symm b) := by
  rw [expand,sum_eq_single b]
  · have one : equality (point b) (point b) = 1 := by
      apply prod_eq_one
      intro j _
      cases h : b j <;> simp [point,h]
    rw [one,one_mul]
  · intro u _ ne
    obtain ⟨j,h⟩ := Function.ne_iff.mp ne
    have zero : equality (point b) (point u) = 0 := by
      apply prod_eq_zero (mem_univ j)
      cases hb : b j <;> cases hu : u j <;> simp_all [point]
    rw [zero,zero_mul]
  · simp

variable (z : Vec k) (i : Fin k) (b : Cube k)
open WhirGateCubic (add mul const sums eq_low weight)
theorem linear (t : Table k) : Low 1 (fun x => evaluate k (cut z i b x) t) := by
  simp only [expand,WhirGateCubic.symm (cut z i b _)]
  exact sums (fun u x => equality (point u) (cut z i b x) * t ((bits k).symm u))
    (fun u => mul (eq_low z i b _) (const (d := 0) _))

abbrev Level (s : Setup) (k : ℕ) := Row s → Fin 2 → Table k
def halves (t : Level s (k+1)) (r : Row s) (x : Vec k) : Fin 4 → K :=
  ![evaluate k x (fun u => t r 0 (false,u)), evaluate k x (fun u => t r 0 (true,u)),
    evaluate k x (fun u => t r 1 (false,u)), evaluate k x (fun u => t r 1 (true,u))]

def node (v : Fin 4 → K) : Fin 2 → K :=
  ![v 0 * v 3 + v 1 * v 2, v 2 * v 3]

def parent (t : Level s (k+1)) : Level s k :=
  fun r l u => node (fun j => t r (if j.val < 2 then 0 else 1) (decide (j.val % 2 = 1),u)) l

theorem boolean_node (t : Level s (k+1)) (r : Row s) (l : Fin 2) :
    node (halves t r (point b)) l = parent t r l ((bits k).symm b) := by
  fin_cases l <;> simp only [halves,node,select] <;> rfl

def mix (x : K) (v : Fin 4 → K) (l : Fin 2) :=
  (1-x)*v (firstBit l) + x*v (secondBit l)

theorem mix_eval (x : Vec (k+1)) (t : Level s (k+1)) (r : Row s) (l : Fin 2) :
    mix (x 0) (halves t r (fun i => x i.succ)) l = evaluate (k+1) x (t r l) := by
  rw [evaluate]
  fin_cases l <;>
    simp [mix,halves,firstBit,secondBit,ExtensionQuery.evaluate_eq_sum,
      mul_add,sum_add_distrib,Finset.mul_sum,mul_left_comm]

variable (t : Level s (k+1)) (r : Row s)
theorem quadratic (l : Fin 2) : Low 2 (fun x => node (halves t r (cut z i b x)) l) := by
  fin_cases l
  · exact add (mul (linear z i b _) (linear z i b _)) (mul (linear z i b _) (linear z i b _))
  · exact mul (linear z i b _) (linear z i b _)

variable (c : Chain s n m) (j : Index s) (a : Memory) (T : Level s (j.val+1+1))

def actual (x : Vec (j.val+1)) (u : Row s) :=
  let v := node (halves T u x)
  weightP c j u * v 0 + weightQ c j u * v 1

def oracle (x : Vec (j.val+1)) :=
  equality (WhirGkrLayout.point c j) x * (∑ u, actual c j T x u) +
    c.zk * maskValue a (maskBase s j) (ew x)

theorem degree (l : Fin (j.val+1)) (u : Cube (j.val+1)) :
    let y := (c.layers j).rho
    Low 3 (fun x => oracle c j a T (cut y l u x)) := by
  let y := (c.layers j).rho
  have h : Low 2 (fun x => ∑ v, actual c j T (cut y l u x) v) :=
    sums (fun v x => actual c j T (cut y l u x) v) (fun v =>
      add (mul (const (d := 0) _) (quadratic y l u T v 0))
        (mul (const (d := 0) _) (quadratic y l u T v 1)))
  have hm : Low 3 (fun x => maskValue a (maskBase s j) (ew (cut y l u x))) :=
    sums (fun v x => ew (cut y l u x) v * pad a (maskBase s j+v.val*4))
      (fun v => mul (weight y l u v) (const (d := 0) _))
  exact add (mul (eq_low y l u _) h) (mul (const (d := 0) _) hm)

def rhoBad (l : Fin (j.val+1)) := badZ (oracle c j a T) (c.layers j).rho l ((c.layers j).poly l)

theorem rho_count (l : Fin (j.val+1)) : (univ.filter (rhoBad c j a T l)).card ≤ 3 := by
  let f := oracle c j a T
  let y := (c.layers j).rho
  let p := (c.layers j).poly l
  have h : Low 3 (fun x => line f y l x - 2^(l.val+1)*horner p x) :=
    WhirGateCubic.sub (sums (fun u x => f (cut y l u x)) (degree c j a T l))
      (mul (const (d := 0) _) (WhirGateSteps.low p))
  by_cases nz : ∃ x, line f y l x ≠ 2^(l.val+1)*horner p x
  · obtain ⟨x,hx⟩ := nz
    exact WhirGateCubic.rare h ⟨x,sub_ne_zero.mpr hx⟩ (fun _ hx => sub_eq_zero.mpr hx.1)
  · have no : ∀ x, ¬ rhoBad c j a T l x := fun _ h => nz h.2
    simp [no]

def reduce (t : Level s (j.val+1)) (u : Row s) :=
  weightP c j u * evaluate _ (WhirGkrLayout.point c j) (t u 0) +
  weightQ c j u * evaluate _ (WhirGkrLayout.point c j) (t u 1)

theorem total :
    ∑ b : Cube (j.val+1), oracle c j a T (point b) =
      (∑ u, reduce c j (parent T) u) +
      ∑ b : Cube (j.val+1), c.zk * maskValue a (maskBase s j) (ew (point b)) := by
  simp only [oracle,sum_add_distrib]
  congr 1
  simp only [Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  simp only [actual,boolean_node,reduce,expand,mul_add,sum_add_distrib,Finset.mul_sum,mul_left_comm]

def Exact (k : ℕ) (h : k ≤ s.layers) (t : Level s (k+1)) :=
  ∀ u, (fun l => unmask a (inputs c k h u l)) =
    halves t u (fun i => coordinates c k h i.succ)

theorem last (ok : Endpoints c j a) (right : Exact c a (j.val+1) j.isLt T) :
    claim c j (j.val+1) = oracle c j a T (c.layers j).rho := by
  have e : eqValue c j = equality (WhirGkrLayout.point c j) (c.layers j).rho := by
    apply prod_congr rfl
    intro i _
    exact add_comm _ _
  have eq (u : Row s) : cross c j u a = actual c j T (c.layers j).rho u := by
    have h : (fun l => unmask a (child c j u l)) = halves T u (c.layers j).rho := right u
    unfold cross actual
    rw [h]
    rfl
  rw [ok.terminal,e]
  simp only [oracle,eq]

theorem rewind (ok : Endpoints c j a) (checks : Checks c j)
    (right : Exact c a (j.val+1) j.isLt T)
    (clean : ∀ l, ¬ rhoBad c j a T l ((c.layers j).rho l)) :
    ∑ u, folded c j u a = ∑ u, reduce c j (parent T) u := by
  let t : Round (j.val+1) :=
    ⟨0,0,claim c j 0,claim c j (j.val+1),c.zk,WhirGkrLayout.point c j,(c.layers j).rho⟩
  have run : WhirGateSteps.Recurrence t (c.layers j).poly (claim c j) :=
    ⟨rfl,fun l => (checks l).symm,WhirGkrLayout.transition c j,rfl⟩
  have h := WhirGateSteps.recoverZ _ t _ _ run (last c j a T ok right) clean
  change claim c j 0 = _ at h
  rw [ok.initial,total] at h
  exact add_right_cancel h


open WhirAuxLinear (combine trap)
open WhirLookupLayout (slots)

abbrev Block (s : Setup) := Row s → Fin 2 → K

def flatten (v : Block s) : Fin (slots s.keys * 2) → K :=
  fun i => v (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

theorem alternate (v : Block s) (x : K) :
    combine (flatten v) x = ∑ u, (x^(2*u.val)*v u 0 + x^(2*u.val+1)*v u 1) := by
  rw [combine,← Equiv.sum_comp (finProdFinEquiv (m := slots s.keys) (n := 2)),
    Fintype.sum_prod_type]
  apply sum_congr rfl
  intro u _
  simp only [Fin.sum_univ_two,flatten,Equiv.symm_apply_apply]
  simp [finProdFinEquiv,Nat.mul_comm,Nat.add_comm]

def alphaBad (v w : Block s) := trap (flatten v - flatten w)

theorem alpha_count (v w : Block s) :
    (univ.filter (alphaBad v w)).card ≤ slots s.keys * 2 := by
  let f := flatten v - flatten w
  let g : Fin (slots s.keys * 2 + 1) → K := Fin.snoc f 0
  apply WhirAuxLinear.witness_count
  intro _ _
  refine ⟨g,?_⟩
  intro x hx
  obtain ⟨eq,l,ne⟩ := hx
  refine ⟨?_,l.castSucc,?_⟩
  · change combine f x = 0 at eq
    rw [combine,Fin.sum_univ_castSucc]
    simpa [g,combine] using eq
  · simpa [g,f] using ne

theorem unbatch (v w : Block s) (x : K) (clean : ¬ alphaBad v w x)
    (h : combine (flatten v) x = combine (flatten w) x) : v = w := by
  have eq := WhirAuxLinear.recover _ _ clean (by rw [WhirAuxLinear.combine_sub,h,sub_self])
  funext u l
  have hx := sub_eq_zero.mp (eq (finProdFinEquiv (u,l)))
  simpa [flatten] using hx

abbrev Message (s : Setup) := Row s → Fin 4 → K
def compress (v : Message s) (x : K) : Block s := fun u => mix x (v u)
def muBad (v w : Message s) (x : K) := compress v x = compress w x ∧ v ≠ w

theorem singleton {F : Type} [Fintype F] (p : F → Prop) [DecidablePred p]
    (h : ∀ x, p x → ∀ y, p y → x = y) : (univ.filter p).card ≤ 1 :=
  card_le_one.mpr fun x hx y hy => h x (mem_filter.mp hx).2 y (mem_filter.mp hy).2

theorem mu_count (v w : Message s) : (univ.filter (muBad v w)).card ≤ 1 := by
  apply singleton
  intro x hx y hy
  have eq := hx.1
  have ne := hx.2
  have eq' := hy.1
  by_contra diff
  apply ne
  funext u
  have two (l : Fin 2) :
      v u (firstBit l) = w u (firstBit l) ∧ v u (secondBit l) = w u (secondBit l) := by
    have h := congrFun (congrFun eq u) l
    have g := congrFun (congrFun eq' u) l
    simp only [compress,mix] at h g
    constructor
    · apply mul_left_cancel₀ (sub_ne_zero.mpr diff)
      linear_combination x*g - y*h
    · apply mul_left_cancel₀ (sub_ne_zero.mpr diff)
      linear_combination (1-y)*h - (1-x)*g
  funext l
  fin_cases l
  · exact (two 0).1
  · exact (two 0).2
  · exact (two 1).1
  · exact (two 1).2


def sent (k : ℕ) (h : k ≤ s.layers) : Message s := fun u l => unmask a (inputs c k h u l)
def truth (k : ℕ) (h : k ≤ s.layers) (t : Level s (k+1)) : Message s :=
  fun u => halves t u (fun i => coordinates c k h i.succ)
def foldedAt (k : ℕ) (h : k ≤ s.layers) (t : Level s (k+1)) : Block s :=
  fun u l => evaluate _ (coordinates c k h) (t u l)
def report (k : ℕ) (h : k ≤ s.layers) :=
  compress (sent c a k h) (coordinates c k h 0)

def Mu (k : ℕ) (h : k ≤ s.layers) (t : Level s (k+1)) :=
  ¬ muBad (sent c a k h) (truth c k h t) (coordinates c k h 0)

theorem unfold_fold (k : ℕ) (h : k ≤ s.layers) (t : Level s (k+1))
    (ok : report c a k h = foldedAt c k h t) (good : Mu c a k h t) :
    Exact c a k h t := by
  have eq : sent c a k h = truth c k h t := by
    by_contra ne
    apply good
    refine ⟨ok.trans ?_,ne⟩
    funext u l
    exact (mix_eval (coordinates c k h) t u l).symm
  exact fun u => congrFun eq u


def Alpha (t : Level s (j.val+1)) :=
  ¬ alphaBad (report c a j.val j.isLt.le) (foldedAt c j.val j.isLt.le t) (c.layers j).alpha

theorem step (ok : Endpoints c j a) (checks : Checks c j)
    (right : Exact c a (j.val+1) j.isLt T)
    (clean : ∀ l, ¬ rhoBad c j a T l ((c.layers j).rho l))
    (batch : Alpha c j a (parent T)) (fold : Mu c a j.val j.isLt.le (parent T)) :
    Exact c a j.val j.isLt.le (parent T) := by
  apply unfold_fold _ _ _ _ _ _ fold
  apply unbatch _ _ _ batch
  rw [alternate,alternate]
  simp only [report,compress,mix,sent,foldedAt,WhirGkrTerminal.layer_inputs,
    WhirGkrTerminal.layer_point]
  exact rewind c j a T ok checks right clean

variable (leaf : Level s (s.layers+1))
def tree (k : ℕ) (h : k ≤ s.layers) : Level s (k+1) :=
  if lt : k < s.layers then parent (tree (k+1) lt)
  else (show k = s.layers by omega).symm ▸ leaf
termination_by s.layers - k

theorem root_leaf : tree leaf s.layers le_rfl = leaf := by
  rw [tree,dite_eq_right (Nat.lt_irrefl _)]

theorem branch : tree leaf j.val j.isLt.le = parent (tree leaf (j.val+1) j.isLt) := by
  rw [tree,dite_eq_left j.isLt]

structure Clean : Prop where
  mu : ∀ k h, Mu c a k h (tree leaf k h)
  alpha : ∀ j, Alpha c j a (tree leaf j.val j.isLt.le)
  rho : ∀ j l, ¬ rhoBad c j a (tree leaf (j.val+1) j.isLt) l ((c.layers j).rho l)

theorem recover (ok : ∀ i, Endpoints c i a) (checks : ∀ i, Checks c i)
    (clean : Clean c a leaf)
    (terminal : report c a s.layers le_rfl = foldedAt c s.layers le_rfl leaf) :
    Exact c a 0 (Nat.zero_le _) (tree leaf 0 (Nat.zero_le _)) := by
  have all := WhirGateSteps.rewind (k := s.layers)
    (fun k => ∀ h : k ≤ s.layers, Exact c a k h (tree leaf k h)) (by
      intro h
      apply unfold_fold _ _ _ _ _ _ (clean.mu _ _)
      rw [root_leaf]
      exact terminal) (by
      intro i ih h
      have m := clean.mu i.val h
      have b := clean.alpha i
      rw [branch] at m b ⊢
      exact step c i a _ (ok i) (checks i) (ih i.isLt) (clean.rho i) b m)
  exact all (Nat.zero_le _)

end
end FormalProof4FHE.HasteBoots.WhirGkrRewind
