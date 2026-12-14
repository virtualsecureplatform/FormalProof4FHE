module
public import FormalProof4FHE.HasteBoots.WhirCompletion
public import Mathlib.LinearAlgebra.Lagrange

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirFoldTransfer
open WhirCosetEvaluation WhirAgreement Polynomial
open Finset hiding fold
open WhirCosetFold (Block Points even odd layer)
open scoped Classical
noncomputable section

variable {F : Type} [Field F] {b k d A E : ℕ}

def layout (b k : ℕ) : Fin (2^b) × Fin (2^k) ≃ Fin (2^(b+k)) :=
  finProdFinEquiv.trans (finCongr (pow_add 2 b k).symm)

theorem address (i : Fin (2^b)) (j : Fin (2^k)) : layout b k (i,j) = addr i j := by
  apply Fin.ext
  change j.val + 2^k * i.val = i.val * 2^k + j.val
  ring

def expand (k : ℕ) (s : Finset (Fin (2^b))) :=
  (s ×ˢ (univ : Finset (Fin (2^k)))).image (layout b k)

theorem size (k : ℕ) (s : Finset (Fin (2^b))) : (expand k s).card = s.card * 2^k := by
  rw [expand,card_image_of_injective _ (layout b k).injective,card_product,card_univ,Fintype.card_fin]

theorem cases_pair {r : ℕ} (i : Fin (2^(r+1))) :
    ∃ j : Fin (2^r), i = even j ∨ i = odd j := by
  have h := i.isLt.trans_eq (pow_succ 2 r)
  refine ⟨⟨i.val/2,by omega⟩,?_⟩
  simp only [Fin.ext_iff,even,odd]
  omega

theorem raised {w : F} (width : b+k ≤ 64) (half : w^(2^(b+k-1)) = -1)
    (i : Fin (2^b)) (r : ℕ) (le : r ≤ k) (j : Fin (2^r)) :
    point w k i j ^ (2^r) = domain (w^(2^k)) b i := by
  induction r with
  | zero =>
    have eq : j = 0 := by apply Fin.ext; have := j.isLt; simp at this ⊢
    simp [eq,point,index,gen,domain]
  | succ r ih =>
    obtain ⟨l,h⟩ := cases_pair j
    obtain ⟨_,neg,square,_⟩ := siblings le width half i l
    rw [pow_succ' (2:ℕ),pow_mul]
    rcases h with h|h
    · rw [h,sq,square,ih (by omega)]
    · rw [h,neg,sq,neg_mul_neg,square,ih (by omega)]

theorem fiber {w : F} (width : b+k ≤ 64) (half : w^(2^(b+k-1)) = -1)
    (i : Fin (2^b)) (j : Fin (2^k)) :
    domain w (b+k) (layout b k (i,j)) ^ (2^k) = domain (w^(2^k)) b i := by
  rw [address]
  simpa [point,gen,domain,addr] using raised width half i k le_rfl j

def liftPoly (k : ℕ) (p : F[X]) := p.comp (X^(2^k))

theorem lift_degree (k : ℕ) {p : F[X]} (hp : p.natDegree < 2^d) :
    (liftPoly k p).natDegree < 2^(d+k) := by
  rw [liftPoly,natDegree_comp,natDegree_X_pow,pow_add]
  exact Nat.mul_lt_mul_of_pos_right hp (by positivity)

theorem lift_eval {w : F} (width : b+k ≤ 64) (half : w^(2^(b+k-1)) = -1)
    (p : F[X]) (i : Fin (2^b)) (j : Fin (2^k)) :
    (liftPoly k p).eval (domain w (b+k) (layout b k (i,j))) =
      p.eval (domain (w^(2^k)) b i) := by
  rw [liftPoly,eval_comp,eval_pow,eval_X,fiber width half]


def repeatWord (k : ℕ) (f : Fin (2^b) → F) : Fin (2^(b+k)) → F :=
  fun x => f ((layout b k).symm x).1

theorem descend_poly {w : F} (width : b+k ≤ 64) (half : w^(2^(b+k-1)) = -1)
    (full : Function.Injective (domain w (b+k)))
    (small : Function.Injective (domain (w^(2^k)) b))
    (s : Finset (Fin (2^b))) (hs : 2^d ≤ s.card) (f : Fin (2^b) → F)
    (p : F[X]) (hp : p.natDegree < 2^(d+k))
    (ag : ∀ x ∈ expand k s, p.eval (domain w (b+k) x) = repeatWord k f x) :
    ∃ q : F[X], q.natDegree < 2^d ∧ ∀ i ∈ s, q.eval (domain (w^(2^k)) b i) = f i := by
  obtain ⟨u,sub,card⟩ := exists_subset_card_eq hs
  let q := Lagrange.interpolate u (domain (w^(2^k)) b) f
  have degree : q.natDegree < 2^d := by
    by_cases z : q = 0
    · rw [z,natDegree_zero]; positivity
    apply (natDegree_lt_iff_degree_lt z).mpr
    rw [← card]
    exact Lagrange.degree_interpolate_lt f small.injOn
  have same : p = liftPoly k q := by
    by_contra ne
    have hp' (x) (hx : x ∈ expand k u) : p.eval (domain w (b+k) x) = repeatWord k f x :=
      ag x (image_mono (layout b k) (product_subset_product sub (Subset.refl _)) hx)
    have hq' (x) (hx : x ∈ expand k u) :
        (liftPoly k q).eval (domain w (b+k) x) = repeatWord k f x := by
      obtain ⟨⟨i,j⟩,hi,rfl⟩ := mem_image.mp hx
      rw [lift_eval width half,repeatWord,Equiv.symm_apply_apply]
      exact Lagrange.eval_interpolate_at_node _ small.injOn (mem_product.mp hi).1
    have h := WhirCounting.intersection _ _ full ne hp (lift_degree k degree) _ _ hp' hq'
    rw [inter_self,size,card,← pow_add] at h
    have pos : 0 < 2^(d+k) := by positivity
    omega
  refine ⟨q,degree,?_⟩
  intro i hi
  let j : Fin (2^k) := 0
  have h := ag _ (mem_image.mpr ⟨(i,j),mem_product.mpr ⟨hi,mem_univ _⟩,rfl⟩)
  rw [same,lift_eval width half,repeatWord,Equiv.symm_apply_apply] at h
  exact h

variable {B : ℕ}

theorem compressed [Fintype F] {w : F} (width : b+k ≤ 64) (half : w^(2^(b+k-1)) = -1)
    (full : Function.Injective (domain w (b+k)))
    (small : Function.Injective (domain (w^(2^k)) b))
    (enough : 2^d ≤ B) (threshold : A ≤ B * 2^k)
    (line : Line (WhirAgreement.code (domain w (b+k)) (2^(d+k)-1) A) E) :
    Line (WhirAgreement.code (domain (w^(2^k)) b) (2^d-1) B) E := by
  intro f g
  refine (card_le_card ?_).trans (line (repeatWord k f) (repeatWord k g))
  intro z hz
  obtain ⟨s,⟨p,hp,ag⟩,miss⟩ := (mem_filter.mp hz).2
  let t : Positions (2^(b+k)) A := ⟨expand k s.val,by
    rw [size]; exact threshold.trans (Nat.mul_le_mul_right _ s.property)⟩
  have pos : 0 < 2^d := by positivity
  have pos' : 0 < 2^(d+k) := by positivity
  refine mem_filter.mpr ⟨mem_univ _,t,⟨liftPoly k p,Nat.le_sub_one_of_lt
    (lift_degree (d := d) k (by omega)),?_⟩,?_⟩
  · intro x hx
    obtain ⟨⟨i,j⟩,hi,rfl⟩ := mem_image.mp hx
    rw [lift_eval width half,ag i (mem_product.mp hi).1]
    simp [repeatWord]
  · rintro ⟨q,dq,hq⟩
    obtain ⟨v,dv,hv⟩ := descend_poly width half full small s.val (enough.trans s.property) g q
      (by omega) hq
    exact miss ⟨v,by omega,hv⟩


open WhirCosetFold (fold pair)

theorem linear (xs : Points F) (k : ℕ) (a e : Block F k) (z : F) (α : Fin k → F) :
    fold xs k (fun j => a j + z * (e j - a j)) α =
      fold xs k a α + z * (fold xs k e α - fold xs k a α) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [fold]
    rw [← ih]
    congr 1
    funext j
    unfold layer pair
    ring

def bits (c : Cube k) : Fin k → F := fun i => if c i then 1 else 0

theorem cons (z : Bool) (c : Cube k) :
    (bits (Fin.cons z c) : Fin (k+1) → F) = Fin.cons (if z then 1 else 0) (bits c) := by
  funext i
  cases i using Fin.cases <;> simp [bits]

theorem affine (xs : Points F) (v : Block F (k+1)) (z : F) (α : Fin k → F) :
    fold xs k (layer (xs k) v z) α =
      fold xs k (layer (xs k) v 0) α +
        z * (fold xs k (layer (xs k) v 1) α - fold xs k (layer (xs k) v 0) α) := by
  rw [← linear]
  congr 1
  funext j
  unfold layer pair
  ring

variable {n : ℕ}

def vertices (xs : Fin n → Points F) (v : Fin n → Block F k) : Cube k → Fin n → F :=
  fun c i => fold (xs i) k (v i) (bits c)

theorem tensor_fold (xs : Fin n → Points F) (v : Fin n → Block F k) (α : Fin k → F) :
    tensor k (vertices xs v) α = fun i => fold (xs i) k (v i) α := by
  induction k with
  | zero => rfl
  | succ k ih =>
    let vs := fun i => layer (xs i k) (v i) (α 0)
    have eq : reduce (vertices xs v) (α 0) = vertices xs vs := by
      funext c i
      simp only [reduce,base,delta,vertices,cons,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,
        smul_eq_mul,fold,Fin.cons_zero,Fin.tail_cons,Bool.false_eq_true,ite_false,ite_true,vs]
      exact (affine _ _ _ _).symm
    rw [tensor,eq,ih]
    rfl

theorem vertex_inj (two : (2:F) ≠ 0) (xs : Points F) (nz : ∀ r < k, ∀ i, xs r i ≠ 0)
    (v u : Block F k) (same : ∀ c : Cube k, fold xs k v (bits c) = fold xs k u (bits c)) :
    v = u := by
  induction k with
  | zero =>
    funext i
    have h : i = 0 := by apply Fin.ext; have := i.isLt; simp at this ⊢
    rw [h]
    exact same Fin.elim0
  | succ k ih =>
    have each (z : Bool) :
        layer (xs k) v (if z then 1 else 0) = layer (xs k) u (if z then 1 else 0) := by
      apply ih (fun r hr => nz r (by omega))
      intro c
      simpa only [cons,fold,Fin.cons_zero,Fin.tail_cons] using same (Fin.cons z c)
    by_contra ne
    exact zero_ne_one (WhirCosetFold.layer_unique two (xs k) (nz k (by omega)) v u ne 0 1
      (each false) (each true))


open WhirSharedSumcheck (folds)

def weave : (k : ℕ) → (Cube k → ℕ → F) → ℕ → F
  | 0, a => a Fin.elim0
  | k+1, a => fun i => weave k (fun c => a (Fin.cons (i%2 == 1) c)) (i/2)

theorem select_bit (z : Bool) (a : Cube (k+1) → ℕ → F) :
    WhirSharedSumcheck.fold (weave (k+1) a) (if z then 1 else 0) =
      weave k (fun c => a (Fin.cons z c)) := by
  funext i
  have h : 2*i/2 = i := by omega
  have t : (2*i+1)/2 = i := by omega
  cases z <;> simp [WhirSharedSumcheck.fold,weave,h,t,show (2*i+1)%2 = 1 by omega]

theorem select (a : Cube k → ℕ → F) (c : Cube k) :
    folds (List.ofFn (bits c)) (weave k a) = a c := by
  induction k with
  | zero =>
    have h : c = Fin.elim0 := by funext i; exact Fin.elim0 i
    rw [h]; simp [weave,folds]
  | succ k ih =>
    rw [← Fin.cons_self_tail c,cons,List.ofFn_succ,folds,Fin.cons_zero,select_bit]
    simp only [Fin.cons_succ]
    exact ih (fun j => a (Fin.cons (c 0) j)) (Fin.tail c)

theorem nz_inv {w : F} (half : w^(2^(b+k-1)) = -1) (i : Fin (2^b)) :
    ∀ r < k, ∀ j, inverses w k i r j ≠ 0 := by
  have nz : w ≠ 0 := by
    intro h
    rw [h,zero_pow (by positivity)] at half
    exact neg_ne_zero.mpr one_ne_zero half.symm
  intro r _ j
  exact pow_ne_zero _ (pow_ne_zero _ nz)

def encoded (w : F) (d k : ℕ) (a : ℕ → F) (i : Fin (2^b)) : Block F k :=
  fun j => value (d+k) a (domain w (b+k) (addr i j))

theorem reconstruct {w : F} (two : (2:F) ≠ 0) (width : b+k ≤ 64)
    (half : w^(2^(b+k-1)) = -1) (d : ℕ) (v : Fin (2^b) → Block F k)
    (a : Cube k → ℕ → F) (i : Fin (2^b))
    (ok : ∀ c, value d (a c) (domain (w^(2^k)) b i) = vertices (inverses w k) v c i) :
    encoded w d k (weave k a) i = v i := by
  apply vertex_inj two (inverses w k i) (nz_inv half i)
  intro c
  unfold encoded
  rw [exact_fold two width half,select]
  exact ok c


theorem poly_degree {m : ℕ} (pos : 0 < m) (a : Fin m → F) :
    (WhirAuxLinear.poly a).natDegree ≤ m-1 := by
  cases m with
  | zero => omega
  | succ m => exact WhirAuxLinear.degree _

theorem of_value (xs : Fin n → F) (s : Positions n B) (d : ℕ) (a : ℕ → F)
    (f : Fin n → F) (ok : ∀ i ∈ s.val, value d a (xs i) = f i) :
    f ∈ WhirAgreement.code xs (2^d-1) B s := by
  refine ⟨WhirAuxLinear.poly (coeffs d a),poly_degree (by positivity) _,?_⟩
  intro i hi
  rw [WhirAuxLinear.evaluate,← power_sum,ok i hi]

theorem to_value (xs : Fin n → F) (s : Positions n B) (d : ℕ) (f : Fin n → F)
    (ok : f ∈ WhirAgreement.code xs (2^d-1) B s) :
    ∃ a : ℕ → F, ∀ i ∈ s.val, value d a (xs i) = f i := by
  obtain ⟨p,dp,h⟩ := ok
  have pos : 0 < 2^d := by positivity
  refine ⟨WhirBooleanRows.decode d p.coeff,?_⟩
  intro i hi
  exact (WhirBooleanRows.deep_eval (d := d) p (by omega) _).trans (h _ hi)

variable [Fintype F]

theorem unique (xs : Fin (2^b) → F) (inj : Function.Injective xs) (s : Finset (Fin (2^b)))
    (hs : 2^d ≤ s.card) (a e : ℕ → F)
    (same : ∀ i ∈ s, value d a (xs i) = value d e (xs i)) :
    ∀ i < 2^d, a i = e i := by
  by_contra miss
  have sub : s ⊆ collisions d a e xs :=
    fun i hi => collision d a e xs miss i (same i hi)
  have h := hs.trans ((card_le_card sub).trans (WhirCosetEvaluation.count d a e inj))
  have pos : 0 < 2^d := by positivity
  omega

def sample (w : F) (d : ℕ) (v : Fin (2^b) → Block F k)
    (α : Fin k → F) (target : ℕ → F) :=
  univ.filter fun i => value d target (domain (w^(2^k)) b i) =
    fold (inverses w k i) k (v i) α

def recovers (w : F) (d : ℕ) (v : Fin (2^b) → Block F k)
    (α : Fin k → F) (target : ℕ → F) :=
  ∃ a : ℕ → F, (∀ i < 2^d, target i = folds (List.ofFn α) a i) ∧
    ∀ j ∈ sample w d v α target, encoded w d k a j = v j

theorem extract {w : F} (two : (2:F) ≠ 0) (width : b+k ≤ 64)
    (pos : 0 < b+k) (half : w^(2^(b+k-1)) = -1)
    (enough : 2^d ≤ B)
    (v : Fin (2^b) → Block F k) :
    ∀ α ∉ tensorBad (WhirAgreement.code (domain (w^(2^k)) b) (2^d-1) B) k
      (vertices (inverses w k) v), ∀ target,
      B ≤ (sample w d v α target).card → recovers w d v α target := by
  let xs := domain (w^(2^k)) b
  have small := WhirCosetEvaluation.injective two width pos half
  let C := WhirAgreement.code xs (2^d-1) B
  let f := vertices (inverses w k) v
  intro α clean target hit
  let s : Positions (2^b) B := ⟨_,hit⟩
  have agree : tensor k f α ∈ C s := by
    apply of_value xs s d target
    unfold f
    rw [tensor_fold]
    exact fun _ hi => (mem_filter.mp hi).2
  have each (c : Cube k) : f c ∈ C s := by by_contra h; exact clean (tensor_mem C k f α s agree c h)
  choose rows ok using fun c => to_value xs s d (f c) (each c)
  let a := weave k rows
  have good (i) (hi : i ∈ s.val) : encoded w d k a i = v i :=
    reconstruct two width half d v rows i (fun c => ok c i hi)
  refine ⟨a,unique xs small s.val (enough.trans hit) _ _ ?_,good⟩
  intro i hi
  have eq := (mem_filter.mp hi).2
  rw [← good i hi] at eq
  unfold encoded at eq
  rw [exact_fold two width half] at eq
  exact eq


/-- A single exceptional set works for every proposed folded row,
even when it is chosen after all the folding challenges. -/
theorem transfer {w : F} (two : (2:F) ≠ 0) (width : b+k ≤ 64)
    (pos : 0 < b+k) (half : w^(2^(b+k-1)) = -1)
    (enough : 2^d ≤ B) (threshold : A ≤ B * 2^k)
    (line : Line (WhirAgreement.code (domain w (b+k)) (2^(d+k)-1) A) E)
    (v : Fin (2^b) → Block F k) :
    ∃ exc : Finset (Fin k → F), exc.card * Fintype.card F ≤ k * E * Fintype.card F ^ k ∧
    ∀ α ∉ exc, ∀ target, B ≤ (sample w d v α target).card → recovers w d v α target := by
  let xs := domain (w^(2^k)) b
  have small := WhirCosetEvaluation.injective two width pos half
  have full : Function.Injective (domain w (b+k)) := by
    simpa using WhirCosetEvaluation.injective (b := b+k) (k := 0) (w := w) two width pos half
  let C := WhirAgreement.code xs (2^d-1) B
  let f := vertices (inverses w k) v
  have bound := compressed width half full small enough threshold line
  refine ⟨tensorBad C k f,tensor_bound bound k f,?_⟩
  exact extract two width pos half enough v

def blocks (A k : ℕ) := (A-1) / 2^k + 1

theorem blocks_iff {m : ℕ} (pos : 0 < A) : blocks A k ≤ m ↔ A ≤ m * 2^k := by
  unfold blocks
  rw [Nat.succ_le_iff,Nat.div_lt_iff_lt_mul (by positivity)]
  omega

theorem needed (h : 2^(d+k) ≤ A) : 2^d ≤ blocks A k := by
  have pos : 0 < A := lt_of_lt_of_le (by positivity) h
  have bound := (blocks_iff (k := k) pos).mp (le_refl _)
  rw [pow_add] at h
  exact Nat.le_of_mul_le_mul_right (h.trans bound) (by positivity)

def close (w : F) (d A : ℕ) (v : Fin (2^b) → Block F k)
    (α : Fin k → F) (target : ℕ → F) :=
  ∃ a : ℕ → F, (∀ i < 2^d, target i = folds (List.ofFn α) a i) ∧
    A ≤ (univ.filter fun x : Fin (2^(b+k)) =>
      value (d+k) a (domain w (b+k) x) =
        v ((layout b k).symm x).1 ((layout b k).symm x).2).card

omit [Fintype F] in
theorem recover_close {w : F} {v : Fin (2^b) → Block F k} {α : Fin k → F} {target : ℕ → F}
    (ok : recovers w d v α target) (hit : A ≤ (sample w d v α target).card * 2^k) :
    close w d A v α target := by
  obtain ⟨a,eq,ag⟩ := ok
  refine ⟨a,eq,?_⟩
  rw [← size] at hit
  refine hit.trans (card_le_card ?_)
  intro x hx
  obtain ⟨⟨i,j⟩,hi,rfl⟩ := mem_image.mp hx
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rw [Equiv.symm_apply_apply,address]
  exact congrFun (ag i (mem_product.mp hi).1) j

open WhirSharedShake WhirJointQueries WhirMachinePrefixes InputIndexedOracle MeasureTheory
open WhirGoldFour (K)
open WhirClassicalRounds (Certificate)
variable {agr : ℚ}

def tested (w : F) (d : ℕ) (v : Fin (2^b) → Block F k) (α : Fin k → F)
    (target : ℕ → F) (js : List ℕ) :=
  ∀ j ∈ js.mergeSort.dedup, ∃ i : Fin (2^b), i.val = j ∧
    fold (inverses w k i) k (v i) α = value d target (domain (w^(2^k)) b i)

theorem search {S : Type} (step : S → OracleMachine.Command S Bool) (start : S)
    (cert : Certificate (2^(b+k)) (2^(d+k)) agr) (check : WhirOrdinary.Checked cert)
    {w : K} (two : (2:K) ≠ 0) (width : b+k ≤ 64) (pos : 0 < b+k)
    (half : w^(2^(b+k-1)) = -1) (v : Fin (2^b) → Block K k) :
    ∃ exc : Finset (Fin k → K),
      exc.card * Fintype.card K ≤ k * ((2^(b+k))^2*2^32-1) * Fintype.card K ^ k ∧
    ∀ α ∉ exc, ∀ (target : ℕ → K) (s : Seed), s.1.length = 32 →
      ∀ (q t g : ℕ), g = 17 ∨ g = 18 → ∀ out : Log (S ⊕ Bool) → Nonce,
      law {u | let nonce := out (past step start q u).run
               powPass (2^(24-g)) (block u (powInput s nonce) 0 64) ∧
               tested w d v α target (positions s nonce b t u) ∧
               ¬ close w d cert.A v α target} ≤
        ((q+1 : ℕ) : ENNReal) * ENNReal.ofReal ((agr^t / ((2^g : ℕ) : ℚ) : ℚ) : ℝ) := by
  have full : Function.Injective (domain w (b+k)) := by
    simpa using WhirCosetEvaluation.injective (b := b+k) (k := 0) (w := w) two width pos half
  have line := WhirOrdinary.gold_line cert _ full check.1 check.2.1 check.2.2.1 check.2.2.2
  have lo := (WhirClassicalRounds.numeric cert).1.1
  have ap : 0 < cert.A := lt_of_lt_of_le (by positivity) lo
  obtain ⟨exc,sz,good⟩ := transfer two width pos half (needed lo)
    ((blocks_iff ap).mp le_rfl) line v
  refine ⟨exc,sz,?_⟩
  intro α outside target s len q t g grind out
  let hits := sample w d v α target
  by_cases h : cert.A ≤ hits.card * 2^k
  · have ok := recover_close (good α outside target ((blocks_iff ap).mpr h)) h
    simp [ok]
  have far : ((expand k hits).card : ℚ) / 2^(b+k) ≤ agr := by
    rw [size]
    refine le_trans ?_ cert.fraction
    push_cast
    exact div_le_div_of_nonneg_right (by exact_mod_cast (le_of_not_ge h)) (by positivity)
  have bound := shared_far_search step s t start len (by positivity) (layout b k)
    (expand k hits) agr (by push_cast; exact far) q g (by omega) grind out
  refine (measure_mono ?_).trans bound
  rintro u ⟨hp,tests,_⟩
  refine ⟨hp,?_⟩
  intro j hj
  obtain ⟨i,hi,eq⟩ := tests j hj
  have mem : i ∈ hits := mem_filter.mpr ⟨mem_univ _,eq.symm⟩
  exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,fun l =>
    mem_image.mpr ⟨(i,l),mem_product.mpr ⟨mem,mem_univ _⟩,rfl⟩⟩,hi⟩

open NativeRootMessage (Digest)
open WhirPriorScalars NativeTranscript WhirGamma
open WhirSharedSumcheck (alphaTag)

abbrev Frame (n : ℕ) := Σ h : ℕ, Cube (h+1) → Fin n → K

variable {r : ℕ} (profile : Digest) (plan : Fin r → Request)
    (read : Input → View r → Frame n)

def bad {I : Type} (C : I → Submodule K (Fin n → K)) (pre : Input) (v : View r) :=
  let f := (read pre v).2
  layerBad C (base f) (delta f)

/-- At each alpha request replay the remaining Boolean folds using
only the prefix and earlier scalar receipts. -/
def Draws (u : World) (log : List Observation) :
    (h : ℕ) → (Cube h → Fin n → K) → (Fin h → K) → Prop
  | 0, _, _ => True
  | h+1, f, α => ∃ pre post v,
      Ready profile pre plan u v ∧ read pre v = ⟨h,f⟩ ∧
      completed profile alphaTag pre post (α 0) (WhirSharedMachine.shared u) log ∧
      Draws u log h (reduce f (α 0)) (Fin.tail α)

variable {S R : Type} (step : S → OracleMachine.Command S R) (start : S) (q : ℕ)

theorem sequential {I : Type} {C : I → Submodule K (Fin n → K)} (line : Line C E) :
    ∃ exc : Set World, law exc ≤ rate q E ∧
    ∀ u ∉ exc, ∀ h f α,
      Draws profile plan read u (WhirSharedMachine.history step q start u).2 h f α →
      α ∉ tensorBad C h f := by
  obtain ⟨exc,sz,good⟩ := charge profile step start q alphaTag plan (bad read C) E
    (fun _ _ => layer_bound line _ _)
  refine ⟨exc,sz,?_⟩
  intro u outside h
  induction h with
  | zero =>
    intro f α _ hit
    obtain ⟨i,hi,j,miss⟩ := (mem_filter.mp hit).2
    have eq : j = Fin.elim0 := by funext l; exact Fin.elim0 l
    rw [eq] at miss
    exact miss hi
  | succ h ih =>
    intro f α draws hit
    rw [Draws] at draws
    obtain ⟨pre,post,v,ready,same,done,rest⟩ := draws
    have clean := good u outside pre post _ done v ready
    unfold bad at clean
    rw [same] at clean
    exact ih _ _ rest (descend C f α hit clean)

theorem adaptive (read : Input → View r → Frame (2^b))
    (cert : Certificate (2^(b+k)) (2^(d+k)) agr) (check : WhirOrdinary.Checked cert)
    {w : K} (two : (2:K) ≠ 0) (width : b+k ≤ 64) (pos : 0 < b+k)
    (half : w^(2^(b+k-1)) = -1) :
    ∃ exc : Set World, law exc ≤ rate q ((2^(b+k))^2*2^32-1) ∧
    ∀ u ∉ exc, ∀ (v : Fin (2^b) → Block K k) (α : Fin k → K),
      Draws profile plan read u (WhirSharedMachine.history step q start u).2 k
        (vertices (inverses w k) v) α →
      ∀ target, cert.A ≤ (sample w d v α target).card * 2^k → close w d cert.A v α target := by
  have full : Function.Injective (domain w (b+k)) := by
    simpa using WhirCosetEvaluation.injective (b := b+k) (k := 0) (w := w) two width pos half
  have line := WhirOrdinary.gold_line cert _ full check.1 check.2.1 check.2.2.1 check.2.2.2
  have lo := (WhirClassicalRounds.numeric cert).1.1
  have ap : 0 < cert.A := lt_of_lt_of_le (by positivity) lo
  have bound := compressed width half full (WhirCosetEvaluation.injective two width pos half)
    (needed lo) ((blocks_iff ap).mp le_rfl) line
  obtain ⟨exc,sz,good⟩ := sequential profile plan read step start q bound
  refine ⟨exc,sz,?_⟩
  intro u outside v α draws target hit
  exact recover_close (extract two width pos half (needed lo) v α
    (good u outside k _ _ draws) target ((blocks_iff ap).mpr hit)) hit


open WhirParameters (round7Aux4M15C128Schedule goldExt4Size)
open WhirClassicalRounds (draws factor indexBits aux14)
open LiftWhirAndGkr (round7AgreementUpper)

def Params (b k d t : ℕ) (agr : ℚ) :=
  0 < b+k ∧ b+k ≤ 17 ∧ agr^t / 2^17 ≤ 1 / 2^130 ∧
  ∃ c : Certificate (2^(b+k)) (2^(d+k)) agr, WhirOrdinary.Checked c

theorem scheduled (i : Fin 4) :
    let s := round7Aux4M15C128Schedule
    Params (indexBits s i.val) (factor s i.val) (s.roundVars i.val - factor s i.val)
      (draws s i.val) (round7AgreementUpper (s.roundLogInvRate i.val)) := by
  have check := WhirOrdinary.all_checked.2.2.2.2 i
  fin_cases i <;> refine ⟨by decide,by decide,by decide +kernel,_,check⟩

theorem rate_bound (width : b+k ≤ 17) :
    rate q ((2^(b+k))^2*2^32-1) ≤ (q : ENNReal) * (1 / 2^189) := by
  have nz : 0 < goldExt4Size := by decide +kernel
  unfold rate
  apply mul_le_mul_of_nonneg_left _ bot_le
  rw [ENNReal.div_le_iff (by positivity) (by finiteness),mul_comm (1 / 2^189 : ENNReal),← mul_div_assoc,mul_one]
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (by finiteness))]
  have le : (2^(b+k))^2 * 2^32 - 1 ≤ (2^17)^2 * 2^32 :=
    (Nat.sub_le _ _).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
      (Nat.pow_le_pow_right (by decide) width) 2))
  exact_mod_cast (Nat.mul_le_mul_right (2^189) le).trans
    (show ((2^17)^2 * 2^32)*2^189 ≤ goldExt4Size by decide +kernel)

theorem scheduled_adaptive {t : ℕ} (params : Params b k d t agr)
    (read : Input → View r → Frame (2^b)) {w : K} (half : w^(2^(b+k-1)) = -1) :
    ∃ c : Certificate (2^(b+k)) (2^(d+k)) agr, WhirOrdinary.Checked c ∧
    ∃ exc : Set World, law exc ≤ (q : ENNReal) * (1 / 2^189) ∧
    ∀ u ∉ exc, ∀ (v : Fin (2^b) → Block K k) (α : Fin k → K),
      Draws profile plan read u (WhirSharedMachine.history step q start u).2 k
        (vertices (inverses w k) v) α →
      ∀ target, c.A ≤ (sample w d v α target).card * 2^k → close w d c.A v α target := by
  obtain ⟨pos,width,_,c,check⟩ := params
  obtain ⟨exc,sz,h⟩ := adaptive profile plan step start q read c check WhirGoldFour.two
    (by omega) pos half
  exact ⟨c,check,exc,sz.trans (rate_bound q width),h⟩


open OracleHistoryCharge ObservationReplay

structure Attempt (b k : ℕ) where
  seed : Seed
  nonce : Nonce
  word : Fin (2^b) → Block K k
  alpha : Fin k → K
  target : ℕ → K

def capSet (w : K) (d A : ℕ) (a : Attempt b k) :=
  let hits := sample w d a.word a.alpha a.target
  if A ≤ hits.card * 2^k then ∅ else hits

theorem cap_card (w : K) (d A : ℕ) (a : Attempt b k) :
    (capSet w d A a).card ≤ (A-1) / 2^k := by
  unfold capSet
  dsimp only
  split
  · simp
  next h =>
    rw [Nat.le_div_iff_mul_le (by positivity)]
    omega

def fresh (t : ℕ) (a : Attempt b k) (log : List Observation) :=
  ∀ i, WhirSharedShake.shift (WhirNonceSearch.request a.seed t a.nonce i) ∉
    footprint (log.map WhirSharedMachine.view)

def valid (w : K) (d t g : ℕ) (a : Attempt b k) (u : World) :=
  a.seed.1.length = 32 ∧
  powPass (2^(24-g)) (block u (powInput a.seed a.nonce) 0 64) ∧
  tested w d a.word a.alpha a.target (positions a.seed a.nonce b t u)

def success (w : K) (d t g A : ℕ) (a : Attempt b k) (u : World) :=
  WhirJointQueries.success (2^(24-g)) (capSet w d A a)
    (observe (powInput a.seed a.nonce) (queryInput a.seed a.nonce t) t (WhirSharedShake.lift u))

theorem hit {w : K} {t g : ℕ} {a : Attempt b k} {u : World}
    (ok : valid w d t g a u) (miss : ¬ A ≤ (sample w d a.word a.alpha a.target).card * 2^k) :
    success w d t g A a u := by
  obtain ⟨len,hp,tests⟩ := ok
  rw [← digest_same a.seed len] at hp
  let hits := sample w d a.word a.alpha a.target
  have each : ∀ j ∈ (positions a.seed a.nonce b t u).mergeSort.dedup, j ∈ hits.image Fin.val := by
    intro j hj
    obtain ⟨i,hi,eq⟩ := tests j hj
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,eq.symm⟩,hi⟩
  rw [unique_iff,← positions_same a.seed _ _ _ u,positions_eq] at each
  refine ⟨hp,?_⟩
  intro i
  have mem := each _ (List.mem_map.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,rfl⟩)
  obtain ⟨j,hj,he⟩ := mem_image.mp mem
  simp only [capSet,miss,ite_false]
  exact (Fin.ext he : j = _) ▸ hj

variable (pick : Fin (q+1) → Log (S ⊕ R) → Attempt b k)

def event (w : K) (d t g A : ℕ) (i : Fin (q+1)) (m : ℕ) : Set World :=
  {u | let h := WhirSharedMachine.history step i.val start u
       let a := pick i (WhirCompletion.ticket step start i.val t m u)
       fresh t a h.2 ∧ success w d t g A a u}

theorem finite_trial (m : ℕ) (w : K) (d t g A : ℕ) (i : Fin (q+1)) (fits : b ≤ 64) :
    law (event step start q pick w d t g A i m) ≤
    ENNReal.ofReal (budget (2^(24-g)) t b ((A-1)/2^k) : ℝ) := by
  let past := WhirCompletion.past step start i.val t m
  let choose := fun p : Log ((S ⊕ R) × List Observation) => pick i p.1
  have h := WhirJointQueries.adaptive WhirSharedShake.shift WhirSharedShake.shift_inj
    (past := past) (WhirCompletion.replay step start i.val t m)
    (fun p => powInput (choose p).seed (choose p).nonce)
    (fun p => queryInput (choose p).seed (choose p).nonce t) t (2^(24-g)) fits
    (fun p => capSet w d A (choose p)) _ (fun _ => cap_card _ _ _ _)
  refine (measure_mono ?_).trans h
  intro u hu
  exact ⟨WhirCompletion.free m u hu.1,hu.2⟩


/-- Passing to eventual identification does not add a union cost for
the auxiliary log length. No measurability of the selector is needed. -/
theorem trial (w : K) (d t g A : ℕ) (i : Fin (q+1)) (fits : b ≤ 64) :
    law {u | ∀ᶠ m in Filter.atTop, u ∈ event step start q pick w d t g A i m} ≤
    ENNReal.ofReal (budget (2^(24-g)) t b ((A-1)/2^k) : ℝ) := by
  let tails (n : ℕ) := {u | ∀ m ≥ n, u ∈ event step start q pick w d t g A i m}
  have mono : Monotone tails := fun _ _ le _ h m hm => h m (le.trans hm)
  refine (measure_mono (t := ⋃ n, tails n) ?_).trans ?_
  · intro u hu
    exact Set.mem_iUnion.mpr (Filter.eventually_atTop.1 hu)
  rw [mono.measure_iUnion]
  exact iSup_le fun n => (measure_mono (s := tails n) (fun _ hu => hu n le_rfl)).trans
    (finite_trial step start q pick n w d t g A i fits)

def unused (t : ℕ) (a : Attempt b k) (u : World) (i : ℕ) :=
  fresh t a (WhirSharedMachine.history step i start u).2

theorem first (t : ℕ) (a : Attempt b k) (u : World) :
    ∃ i : Fin (q+1), unused step start t a u i.val ∧
      (i.val = q ∨ ¬ unused step start t a u (i.val+1)) := by
  induction q with
  | zero =>
    refine ⟨0,?_,Or.inl rfl⟩
    have empty : (WhirSharedMachine.history step 0 start u).2 = [] := by
      unfold WhirSharedMachine.history
      rw [OracleMachine.take]
      cases step start <;> rfl
    simp [unused,fresh,empty,footprint]
  | succ q ih =>
    by_cases h : unused step start t a u (q+1)
    · exact ⟨Fin.last _,h,Or.inl rfl⟩
    obtain ⟨i,hi,eq|next⟩ := ih
    · exact ⟨i.castSucc,hi,Or.inr (by simpa only [Fin.val_castSucc,eq] using h)⟩
    · exact ⟨i.castSucc,hi,Or.inr next⟩

/-- The opening must be reconstructible from the history just before
the first probe, or at output if neither stream was probed. -/
def covered (t : ℕ) (a : Attempt b k) (u : World) :=
  ∀ i : Fin (q+1), unused step start t a u i.val →
    (i.val = q ∨ ¬ unused step start t a u (i.val+1)) →
    ∀ᶠ m in Filter.atTop, pick i (WhirCompletion.ticket step start i.val t m u) = a

theorem query_budget (c : Certificate (2^(b+k)) (2^(d+k)) agr)
    {t g : ℕ} (grind : g = 17 ∨ g = 18) (cost : agr^t / 2^17 ≤ 1 / 2^130) :
    budget (2^(24-g)) t b ((c.A-1)/2^k) ≤ 1 / 2^130 := by
  have frac : (((c.A-1)/2^k : ℕ) : ℚ) / 2^b ≤ agr := by
    refine le_trans ?_ c.fraction
    rw [Nat.cast_pow,Nat.cast_ofNat,pow_add (2:ℚ),div_le_div_iff₀ (by positivity) (by positivity),
      mul_comm (2^b : ℚ) (2^k),← mul_assoc]
    have h : (c.A-1)/2^k * 2^k ≤ c.A := (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)
    exact_mod_cast Nat.mul_le_mul_right (2^b) h
  refine le_trans ?_ cost
  unfold budget
  rw [div_eq_inv_mul (agr^t)]
  apply mul_le_mul _ (pow_le_pow_left₀ (by positivity) frac _) (by positivity) (by positivity)
  rcases grind with rfl|rfl <;> norm_num

/-- Keep the same certificate at the input and output of adjacent folds. -/
theorem fixed {t g : ℕ} (params : Params b k d t agr) (grind : g = 17 ∨ g = 18)
    (c : Certificate (2^(b+k)) (2^(d+k)) agr) (check : WhirOrdinary.Checked c)
    (read : Input → View r → Frame (2^b)) {w : K} (half : w^(2^(b+k-1)) = -1) :
    ∃ exc : Set World, law exc ≤ (q : ENNReal) * (1 / 2^189) +
        ((q+1 : ℕ) : ENNReal) * ENNReal.ofReal ((1 / 2^130 : ℚ) : ℝ) ∧
    ∀ u ∉ exc, ∀ a : Attempt b k, covered step start q pick t a u →
      Draws profile plan read u (WhirSharedMachine.history step q start u).2 k
        (vertices (inverses w k) a.word) a.alpha →
      valid w d t g a u → close w d c.A a.word a.alpha a.target := by
  obtain ⟨e1,sz,good⟩ := adaptive profile plan step start q read c check WhirGoldFour.two
    (by have := params.2.1; omega) params.1 half
  let bad := fun i => {u | ∀ᶠ m in Filter.atTop, u ∈ event step start q pick w d t g c.A i m}
  have bound (i) : law (bad i) ≤ ENNReal.ofReal ((1 / 2^130 : ℚ) : ℝ) :=
    (trial step start q pick w d t g c.A i (by have := params.2.1; omega)).trans
      (WhirRomSecurity.ofReal_rat_le_of_le (query_budget c grind params.2.2.1))
  refine ⟨e1 ∪ ⋃ i, bad i,(measure_union_le _ _).trans
    (add_le_add (sz.trans (rate_bound q params.2.1)) ((measure_iUnion_fintype_le law bad).trans ?_)),?_⟩
  · simpa [Finset.sum_const] using Finset.sum_le_sum (s := univ) (fun i _ => bound i)
  intro u out a sel draws ok
  apply good u (fun h => out (Or.inl h)) _ _ draws
  by_contra miss
  obtain ⟨i,free,atProbe⟩ := first step start q t a u
  apply out
  refine Or.inr (Set.mem_iUnion.mpr ⟨i,?_⟩)
  filter_upwards [sel i free atProbe] with m eq
  simp only [event,Set.mem_ofPred_eq,eq]
  exact ⟨free,hit ok miss⟩

theorem combined {t g : ℕ} (params : Params b k d t agr) (grind : g = 17 ∨ g = 18)
    (read : Input → View r → Frame (2^b)) {w : K} (half : w^(2^(b+k-1)) = -1) :
    ∃ c : Certificate (2^(b+k)) (2^(d+k)) agr, WhirOrdinary.Checked c ∧
    ∃ exc : Set World, law exc ≤ (q : ENNReal) * (1 / 2^189) +
        ((q+1 : ℕ) : ENNReal) * ENNReal.ofReal ((1 / 2^130 : ℚ) : ℝ) ∧
    ∀ u ∉ exc, ∀ a : Attempt b k, covered step start q pick t a u →
      Draws profile plan read u (WhirSharedMachine.history step q start u).2 k
        (vertices (inverses w k) a.word) a.alpha →
      valid w d t g a u → close w d c.A a.word a.alpha a.target := by
  obtain ⟨c,check⟩ := params.2.2.2
  exact ⟨c,check,fixed profile plan step start q pick params grind c check read half⟩

end
end FormalProof4FHE.HasteBoots.WhirFoldTransfer
