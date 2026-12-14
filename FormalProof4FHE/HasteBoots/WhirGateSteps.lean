module
public import FormalProof4FHE.HasteBoots.WhirGateCubic

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirGateSteps
open WhirGoldFour (K)
open WhirGateMask WhirGateLayout WhirGateCubic WhirOtp Finset
open scoped Classical
noncomputable section

variable {k n m : ℕ}

def partialPoint (z : Vec k) (l : ℕ) (b : Cube k) : Vec k :=
  fun j => if j.val < l then z j else point b j

def toggle (i : Fin k) : Equiv.Perm (Cube k) :=
  let f := fun (b : Cube k) j => if j = i then !(b j) else b j
  have inv : Function.Involutive f := by
    intro b
    funext j
    by_cases h : j = i <;> simp [f,h]
  ⟨f,f,inv,inv⟩

variable (z : Vec k) (i : Fin k) (b : Cube k)

theorem prev : partialPoint z i.val b = cut z i b (point b i) := by
  funext j
  by_cases h : j = i <;> simp [partialPoint,cut,h]

theorem next : partialPoint z (i.val+1) b = cut z i b (z i) := by
  funext j
  by_cases h : j = i
  · simp [partialPoint,cut,h]
  · have lt : j.val < i.val+1 ↔ j < i := by omega
    simp [partialPoint,cut,h,lt]

theorem switch : partialPoint z i.val (toggle i b) = cut z i b (1-point b i) := by
  rw [prev]
  funext j
  by_cases h : j = i
  all_goals have tg (l : Fin k) : toggle i b l = if l = i then !(b l) else b l := rfl
  · by_cases t : b i = true <;> simp [cut,h,point,tg,t]
  · simp [cut,h,point,tg]

def total (f : Vec k → K) (z : Vec k) (l : ℕ) := ∑ u : Cube k, f (partialPoint z l u)
def line (f : Vec k → K) (z : Vec k) (i : Fin k) (x : K) := ∑ u : Cube k, f (cut z i u x)

theorem split_sum (f : Vec k → K) :
    line f z i 0 + line f z i 1 = 2 * total f z i.val := by
  rw [two_mul,total]
  have h := Equiv.sum_comp (toggle i) (fun u => f (partialPoint z i.val u))
  calc
    _ = ∑ u : Cube k, (f (partialPoint z i.val u) + f (partialPoint z i.val (toggle i u))) := by
      rw [line,line,← sum_add_distrib]
      apply sum_congr rfl
      intro u _
      rw [switch,prev]
      by_cases t : u i = true <;> simp [point,t,add_comm]
    _ = _ := by rw [sum_add_distrib,h]

abbrev Msg := Fin 4 → K
def horner (p : Msg) (x : K) := p 0 + x * (p 1 + x * (p 2 + x * p 3))
def boolean (p : Msg) := p 0 + p 0 + p 1 + p 2 + p 3

theorem endpoints (p : Msg) : horner p 0 + horner p 1 = boolean p := by
  simp only [horner,boolean,zero_mul,one_mul,add_zero,add_assoc]

theorem low (p : Msg) : Low 3 (horner p) := by
  have iden : Low 1 (fun x => x) := ⟨Polynomial.X,by simp,fun x => by simp⟩
  exact add (const _) (mul iden (add (const _) (mul iden
    (add (const _) (mul iden (const (d := 0) _))))))

def badZ (f : Vec k → K) (z : Vec k) (i : Fin k) (p : Msg) (x : K) :=
  line f z i x = 2^(i.val+1)*horner p x ∧
    ∃ y, line f z i y ≠ 2^(i.val+1)*horner p y

def badR (f : Vec k → K) (z : Vec k) (i : Fin k) (x : K) :=
  (∀ u : Cube k, f (cut z i u x) = 0) ∧
    ∃ u : Cube k, ∃ y, f (cut z i u y) ≠ 0

variable (c : Circuit n m k) (a g : Memory)

theorem countZ (r : Vec k) (rho : K) (p : Msg) :
    (univ.filter (badZ (masked c a g r rho) z i p)).card ≤ 3 := by
  let f := masked c a g r rho
  have h : Low 3 (fun x => line f z i x - 2^(i.val+1)*horner p x) :=
    sub (sums (fun u x => f (cut z i u x)) (fun u => cubic z i u c a g r rho))
      (mul (const (d := 0) _) (low p))
  by_cases nz : ∃ y, line f z i y ≠ 2^(i.val+1)*horner p y
  · obtain ⟨y,hy⟩ := nz
    exact rare h ⟨y,sub_ne_zero.mpr hy⟩ (fun _ hx => sub_eq_zero.mpr hx.1)
  · have no : ∀ x, ¬ badZ (masked c a g r rho) z i p x := fun _ h => nz h.2
    simp [no]

theorem countR : (univ.filter (badR (aggregate c a g) z i)).card ≤ 1 := by
  by_cases nz : ∃ u : Cube k, ∃ y, aggregate c a g (cut z i u y) ≠ 0
  · obtain ⟨u,h⟩ := nz
    exact rare (multi z i u c a g) h (fun _ hx => hx.1 u)
  · have no : ∀ x, ¬ badR (aggregate c a g) z i x := fun _ h => nz h.2
    simp [no]

theorem rewind (P : ℕ → Prop) (last : P k) (back : ∀ j : Fin k, P (j.val+1) → P j.val) :
    P 0 := by
  have h (d : ℕ) (le : d ≤ k) : P (k-d) := by
    induction d with
    | zero => exact last
    | succ d ih =>
      apply back ⟨k-(d+1),by omega⟩
      change P (k-(d+1)+1)
      rw [show k-(d+1)+1 = k-d by omega]
      exact ih (by omega)
  simpa using h k le_rfl

theorem full (u : Cube k) : partialPoint z k u = z := by
  funext j
  simp [partialPoint,j.isLt]

theorem empty_point (u : Cube k) : partialPoint z 0 u = point u := by
  funext j
  simp [partialPoint]

theorem recoverR (f : Vec k → K) (last : f z = 0) (clean : ∀ j, ¬ badR f z j (z j)) :
    ∀ u : Cube k, f (point u) = 0 := by
  have h := rewind (k := k) (fun l => ∀ u : Cube k, f (partialPoint z l u) = 0)
    (by simp only [full,last,forall_const]) (by
      intro j ih u
      rw [prev]
      by_contra ne
      exact clean j ⟨fun v => by rw [← next]; exact ih v,u,_,ne⟩)
  simpa [empty_point] using h

structure Recurrence (t : Round k) (p : Fin k → Msg) (claim : ℕ → K) : Prop where
  start : claim 0 = t.initial
  before : ∀ j, claim j.val = boolean (p j)
  after : ∀ j, claim (j.val+1) = horner (p j) (t.z j)
  finish : claim k = t.current

theorem recoverZ (f : Vec k → K) (t : Round k) (p : Fin k → Msg) (claim : ℕ → K)
    (run : Recurrence t p claim) (last : t.current = f t.z)
    (clean : ∀ j, ¬ badZ f t.z j (p j) (t.z j)) :
    t.initial = ∑ u : Cube k, f (point u) := by
  have h := rewind (k := k) (fun l => total f t.z l = 2^l * claim l) (by
    simp [total,full,run.finish,last]) (by
      intro j ih
      have atZ : line f t.z j (t.z j) = 2^(j.val+1)*horner (p j) (t.z j) := by
        rw [run.after] at ih
        simpa only [total,next,line] using ih
      have all (x : K) : line f t.z j x = 2^(j.val+1)*horner (p j) x := by
        by_contra ne
        exact clean j ⟨atZ,x,ne⟩
      apply mul_left_cancel₀ WhirGoldFour.two
      rw [← split_sum,all,all,← mul_add,endpoints,run.before,pow_succ,mul_comm _ (2:K),mul_assoc])
  simpa [total,empty_point,run.start] using h.symm

theorem sound (t : Round k) (p : Fin k → Msg) (claim : ℕ → K)
    (run : Recurrence t p claim) (ok : ((terminal c t).bind a g).Consistent)
    (cz : ∀ j, ¬ badZ (masked c a g t.r t.rho) t.z j (p j) (t.z j))
    (cr : ∀ j, ¬ badR (aggregate c a g) t.r j (t.r j)) : Correct c a g := by
  have last : t.current = masked c a g t.r t.rho t.z := (concrete c t a g ok).2.2.2.2.2
  exact gates c a g (recoverR _ _ (cancel c a g t ok (recoverZ _ t p claim run last cz)) cr)

end
end FormalProof4FHE.HasteBoots.WhirGateSteps
