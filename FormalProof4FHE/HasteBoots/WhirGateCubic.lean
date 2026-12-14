module
public import FormalProof4FHE.HasteBoots.WhirGateMask

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirGateCubic
open WhirGoldFour (K)
open WhirGateMask WhirGateLayout WhirOtp Finset Polynomial
open scoped Classical
noncomputable section

variable {k n m d : ℕ}
abbrev Vec (k : ℕ) := Fin k → K

def Low (d : ℕ) (f : K → K) :=
  ∃ p : K[X], p.natDegree ≤ d ∧ ∀ x, p.eval x = f x

variable {f g : K → K} {e : ℕ}

theorem const (a : K) : Low d (fun _ => a) :=
  ⟨C a,by simp,fun _ => eval_C⟩

theorem mono (h : Low d f) (le : d ≤ e) : Low e f := by
  obtain ⟨p,hp,hf⟩ := h
  exact ⟨p,hp.trans le,hf⟩

theorem add (a : Low d f) (b : Low d g) : Low d (fun x => f x + g x) := by
  obtain ⟨p,hp,hf⟩ := a
  obtain ⟨q,hq,hg⟩ := b
  exact ⟨p+q,natDegree_add_le_of_degree_le hp hq,fun x => by rw [eval_add,hf,hg]⟩

theorem sub (a : Low d f) (b : Low d g) : Low d (fun x => f x - g x) := by
  obtain ⟨p,hp,hf⟩ := a
  obtain ⟨q,hq,hg⟩ := b
  exact ⟨p-q,(natDegree_sub_le p q).trans (max_le hp hq),fun x => by rw [eval_sub,hf,hg]⟩

theorem mul (a : Low d f) (b : Low e g) : Low (d+e) (fun x => f x * g x) := by
  obtain ⟨p,hp,hf⟩ := a
  obtain ⟨q,hq,hg⟩ := b
  exact ⟨p*q,natDegree_mul_le.trans (Nat.add_le_add hp hq),fun x => by rw [eval_mul,hf,hg]⟩

theorem sums {I : Type} [Fintype I] (u : I → K → K) (h : ∀ i, Low d (u i)) :
    Low d (fun x => ∑ i, u i x) := by
  choose p hp eq using h
  exact ⟨∑ i, p i,by apply natDegree_sum_le_of_forall_le; exact fun i _ => hp i,
    fun x => by simp only [eval_finsetSum,eq]⟩

theorem product (u : Fin k → K → K) (i : Fin k) (h : Low 1 (u i))
    (fixed : ∀ j, j ≠ i → ∀ x, u j x = u j 0) : Low 1 (fun x => ∏ j, u j x) := by
  have eq : (fun x => ∏ j, u j x) = fun x => u i x * ∏ j ∈ univ.erase i, u j 0 := by
    funext x
    rw [← mul_prod_erase _ _ (mem_univ i)]
    exact congrArg (u i x * ·) (prod_congr rfl (fun j hj => fixed j (mem_erase.mp hj).1 x))
  rw [eq]
  exact mul h (const (d := 0) _)

def cut (z : Vec k) (i : Fin k) (b : Cube k) (x : K) : Vec k :=
  fun j => if j < i then z j else if j = i then x else point b j

variable (z : Vec k) (i : Fin k) (b : Cube k)

theorem single (j : Fin k) : Low 1 (fun x => cut z i b x j) := by
  by_cases h : j = i
  · subst j
    exact ⟨X,by simp,fun x => by simp [cut]⟩
  · simp only [cut,ite_eq_right h]
    exact const _

theorem table (l : ℕ) : Low 1 (fun x => eqTable (cut z i b x) l) := by
  apply product (fun j x => if l.testBit j.val then cut z i b x j else 1-cut z i b x j) i
  · split
    · exact single _ _ _ _
    · exact sub (const _) (single _ _ _ _)
  · intro j hj x
    simp [cut,hj]

theorem linear (a : Vec d) : Low 1 (fun x => atPoint (cut z i b x) a) :=
  sums (fun j x => eqTable (cut z i b x) j.val * a j)
    (fun j => mul (table z i b j.val) (const (d := 0) _))

def equality (r y : Vec k) := ∏ j, ((1-r j)*(1-y j)+r j*y j)

theorem eq_low (r : Vec k) : Low 1 (fun x => equality r (cut z i b x)) := by
  apply product (fun j x => (1-r j)*(1-cut z i b x j)+r j*cut z i b x j) i
  · exact add (mul (const (d := 0) _) (sub (const _) (single z i b i)))
      (mul (const (d := 0) _) (single z i b i))
  · intro j hj x
    simp [cut,hj]

theorem weight (j : Fin (1+3*k)) : Low 3 (fun x => ew (cut z i b x) j) := by
  by_cases h : j.val = 0
  · simp only [ew,h,dite_true]
    exact const _
  · simp only [ew,dite_eq_right h]
    obtain ⟨p,hp,hf⟩ := single z i b ⟨(j.val-1)/3,by omega⟩
    refine ⟨p^((j.val-1)%3+1),?_,fun x => by rw [eval_pow,hf]⟩
    rw [natDegree_pow]
    exact (Nat.mul_le_mul_left _ hp).trans (by omega)

variable (c : Circuit n m k) (a g : Memory)

def gap (y : Vec k) :=
  atPoint y (fun j => affine a (c.gates j).a) * atPoint y (fun j => affine a (c.gates j).b) -
    (atPoint y (fun j : Fin (2^k) => pad g (0+j.val*4)) -
      atPoint y (fun j => pad a (c.gates j).offset))

def masked (r : Vec k) (rho : K) (y : Vec k) :=
  equality r y * gap c a g y + rho * maskValue a c.gm (ew y)

theorem cubic (r : Vec k) (rho : K) :
    Low 3 (fun x => masked c a g r rho (cut z i b x)) := by
  have h : Low 2 (fun x => gap c a g (cut z i b x)) :=
    sub (mul (linear z i b _) (linear z i b _))
      (mono (sub (linear z i b _) (linear z i b _)) (by decide))
  have mask : Low 3 (fun x => maskValue a c.gm (ew (cut z i b x))) :=
    sums (fun j x => ew (cut z i b x) j * pad a (c.gm+j.val*4))
      (fun j => mul (weight z i b j) (const (d := 0) _))
  exact add (mul (eq_low z i b r) h) (mul (const (d := 0) rho) mask)

def aggregate (r : Vec k) := ∑ u : Cube k, equality r (point u) * gap c a g (point u)

theorem symm (x y : Vec k) : equality x y = equality y x := by
  apply prod_congr rfl
  intro j _
  rw [mul_comm (1-x j),mul_comm (x j)]

theorem multi : Low 1 (fun x => aggregate c a g (cut z i b x)) := by
  unfold aggregate
  simp only [symm (cut z i b _)]
  exact sums (fun u x => equality (point u) (cut z i b x) * gap c a g (point u))
    (fun u => mul (eq_low z i b _) (const (d := 0) _))

theorem cancel (t : Round k) (ok : ((terminal c t).bind a g).Consistent)
    (h : t.initial = ∑ u : Cube k, masked c a g t.r t.rho (point u)) :
    aggregate c a g t.r = 0 := by
  rw [initial c t a g ok] at h
  simp only [masked,sum_add_distrib] at h
  exact add_right_cancel (h.symm.trans (zero_add _).symm)

theorem rare {F : Type} [Field F] [Fintype F] {f : F → F} {bad : F → Prop} [DecidablePred bad] (h : ∃ p : F[X], p.natDegree ≤ d ∧ ∀ x, p.eval x = f x)
    (nz : ∃ x, f x ≠ 0) (roots : ∀ x, bad x → f x = 0) :
    (univ.filter bad).card ≤ d := by
  obtain ⟨p,hp,eq⟩ := h
  obtain ⟨y,hy⟩ := nz
  have nonzero : p ≠ 0 := fun e => hy (by rw [← eq,e,eval_zero])
  refine (card_le_degree_of_subset_roots (p := p) ?_).trans hp
  intro x hx
  exact (mem_roots nonzero).mpr ((eq x).trans (roots x (mem_filter.mp hx).2))

theorem select : aggregate c a g (point b) = gap c a g (point b) := by
  rw [aggregate,sum_eq_single b]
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

def bits (k j : ℕ) : Cube k := fun l => j.testBit l.val

theorem inject (x y : ℕ) (hx : x < 2^k) (hy : y < 2^k)
    (eq : bits k x = bits k y) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases lt : j < k
  · exact congrFun eq ⟨j,lt⟩
  · have le := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_gt lt)
    rw [Nat.testBit_eq_false_of_lt (hx.trans_le le),Nat.testBit_eq_false_of_lt (hy.trans_le le)]

theorem at_bits (v : Vec d) (le : d ≤ 2^k) (j : Fin d) :
    atPoint (point (bits k j.val)) v = v j := by
  rw [atPoint,sum_eq_single j]
  · have one : eqTable (point (bits k j.val)) j.val = 1 := by
      apply prod_eq_one
      intro l _
      simp only [point,bits]
      by_cases h : j.val.testBit l.val = true <;> simp [h]
    rw [one,one_mul]
  · intro l _ ne
    have diff : bits k l.val ≠ bits k j.val := fun e =>
      ne (Fin.ext (inject _ _ (l.isLt.trans_le le) (j.isLt.trans_le le) e))
    obtain ⟨p,hp⟩ := Function.ne_iff.mp diff
    have zero : eqTable (point (bits k j.val)) l.val = 0 := by
      apply prod_eq_zero (mem_univ p)
      simp only [point,bits] at hp ⊢
      by_cases hl : l.val.testBit p.val = true <;> by_cases hj : j.val.testBit p.val = true <;> simp_all
    rw [zero,zero_mul]
  · simp

def Correct := ∀ j, affine a (c.gates j).a * affine a (c.gates j).b =
    pad g (j.val*4) - pad a (c.gates j).offset

theorem gates (zero : ∀ u : Cube k, aggregate c a g (point u) = 0) : Correct c a g := by
  intro j
  have h := zero (bits k j.val)
  rw [select,gap,at_bits _ c.padded j,at_bits _ c.padded j,
    at_bits _ (le_refl (2^k)) (⟨j.val,j.isLt.trans_le c.padded⟩ : Fin (2^k)),
    at_bits _ c.padded j,sub_eq_zero] at h
  simpa only [zero_add] using h

end
end FormalProof4FHE.HasteBoots.WhirGateCubic
