module
public import FormalProof4FHE.HasteBoots.WhirIncidence

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirFiber

open WhirAgreement WhirClassicalRounds WhirLine WhirInterpolation WhirIncidence
open WhirCounting (jet plug Regular fiber CurveCover)
open Finset Polynomial
open scoped Classical
noncomputable section

variable {F : Type} [Field F] {n D A m B J Z d L k : ℕ}

def affine (r : Graph F) : F[X][X] := C r.1 + X * C r.2

def tangent (r : Graph F) : F[X][X] := C r.1.derivative + X * C r.2.derivative

/-- The separant at stage i, restricted to an affine graph. The outer
variable is the challenge and the coefficients are polynomials in X. -/
def separant (q : VectorP F D A m B J) (i : ℕ) (r : Graph F) : F[X][X] :=
  ∑ j, let b := j.2.1.1.val
       let a := j.1.val-b
       (b.choose i : F[X][X]) * ((q j).map C * C (X ^ j.2.1.2.val)) *
         affine r ^ a * ((b-i : ℕ) : F[X][X]) * tangent r ^ (b-i-1)

theorem restrict_eval (q : VectorP F D A m B J) (i : ℕ) (r : Graph F) (z : F) :
    (separant q i r).eval (C z) =
      plug (derivative (hasseDeriv i (jet (Coeff q z)))) (atZ r z) := by
  simp only [separant,eval_finsetSum,eval_mul,eval_pow,eval_natCast,eval_C,affine,tangent,
    eval_add,eval_X,plug,jet,map_sum,hasseDeriv_monomial,derivative_monomial,
    Polynomial.map_sum,Polynomial.map_monomial,coe_evalRingHom,eval_monomial,
    Coeff,atZ,derivative_add,derivative_C_mul]
  apply sum_congr rfl
  intro j _
  rw [eval_map,eval₂_at_apply]
  simp only [← C_mul_X_pow_eq_monomial]
  ring

theorem restrict_degree (q : VectorP F D A m B J) (i : ℕ) (r : Graph F)
    (weight : ∀ j, Weight j.1.val Z (q j)) : (separant q i r).natDegree ≤ Z := by
  apply natDegree_sum_le_of_forall_le
  intro j _
  by_cases zero : q j = 0
  · simp [zero]
  have bound := weight j zero
  dsimp only
  unfold affine tangent
  compute_degree
  all_goals omega

/-- A solution graph of a derivative equation, regular at some point. -/
def branch (q : VectorP F D A m B J) (i : ℕ) (r : Graph F) :=
  (∀ z, plug (hasseDeriv i (jet (Coeff q z))) (atZ r z) = 0) ∧
  ∃ z, Regular (jet (Coeff q z)) i (atZ r z)

variable [Fintype F]

def singular (q : VectorP F D A m B J) (i : ℕ) (r : Graph F) :=
  univ.filter fun z => ¬ Regular (jet (Coeff q z)) i (atZ r z)

theorem singular_card (q : VectorP F D A m B J) (i : ℕ) (r : Graph F)
    (weight : ∀ j, Weight j.1.val Z (q j)) (h : branch q i r) :
    (singular q i r).card ≤ Z := by
  obtain ⟨z,hz⟩ := h.2
  have nz : separant q i r ≠ 0 := by
    intro eq
    apply hz.2
    rw [← restrict_eval,eq,eval_zero]
  rw [← card_image_of_injective _ (C_injective (R := F))]
  refine (card_le_degree_of_subset_roots ?_).trans (restrict_degree q i r weight)
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  rw [mem_roots nz,IsRoot,restrict_eval]
  by_contra ne
  exact (mem_filter.mp hy).2 ⟨h.1 y,ne⟩

theorem specialize_all (q : VectorP F D A m B J) (i : ℕ)
    (weight : ∀ j, Weight j.1.val Z (q j)) (s : Finset (Graph F))
    (roots : ∀ r ∈ s, branch q i r)
    (size : s.card * Z + s.card^2 < Fintype.card F) :
    ∃ z, Set.InjOn (fun r => atZ r z) s ∧
      ∀ r ∈ s, Regular (jet (Coeff q z)) i (atZ r z) := by
  let bad := s.biUnion (singular q i) ∪ (s ×ˢ s).biUnion clashes
  have sz : bad.card < Fintype.card F := by
    refine lt_of_le_of_lt ((card_union_le _ _).trans (Nat.add_le_add
      (card_biUnion_le.trans (sum_le_sum fun r hr => singular_card q i r weight (roots r hr)))
      (card_biUnion_le.trans (sum_le_sum fun r _ => clashes_card r)))) ?_
    simpa only [sum_const,smul_eq_mul,mul_one,card_product,← sq] using size
  obtain ⟨z,hz⟩ : ∃ z, z ∉ bad := by
    by_contra! all
    rw [eq_univ_of_forall all,card_univ] at sz
    exact Nat.lt_irrefl _ sz
  refine ⟨z,?_,?_⟩
  · intro r hr t ht eq
    by_contra diff
    exact hz (mem_union_right _ (mem_biUnion.mpr ⟨(r,t),mem_product.mpr ⟨hr,ht⟩,
      mem_filter.mpr ⟨mem_univ _,diff,eq⟩⟩))
  intro r hr
  by_contra fail
  exact hz (mem_union_left _ (mem_biUnion.mpr ⟨r,hr,mem_filter.mpr ⟨mem_univ _,fail⟩⟩))

def cap (n D J : ℕ) := n * (J*(1+2*D*J) + J*(1+2*D*J)) + 1

theorem cap_bound (hd : d ≤ J) (i : ℕ) :
    (n-D)*fiber D J d i + 1 ≤ cap n D J := by
  unfold cap fiber
  dsimp only
  have b : 1+(2*D-3)*(J-i-1) ≤ 1+2*D*J := by gcongr <;> omega
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul (by omega)
  exact Nat.add_le_add (Nat.mul_le_mul (by omega) (le_trans (min_le_left _ _) b))
    (Nat.mul_le_mul (by omega) (le_trans (Nat.sub_le _ _) b))

omit [Fintype F] in
theorem fixed_count (xs ys : Fin n → F) (distinct : Function.Injective xs)
    (hk : 1 < k) (hn : L ≤ n) (Q : F[X][X][X]) (i w : ℕ)
    (geom : CurveCover Q k i w) (s : Finset F[X])
    (h : ∀ p ∈ s, WhirCounting.Close k L xs ys p ∧ Regular Q i p) :
    s.card * (L-(k-1)) ≤ (n-(k-1))*w := by
  obtain ⟨r,parts,cost,ok,all,size⟩ := geom s
    (fun p hp => ⟨(h p hp).1.1,(h p hp).2⟩)
  have pieces : cover s w WhirCounting.Sections := ⟨r,parts,cost,ok,all,size⟩
  apply aggregate pieces
  intro t sub b pos cut
  exact WhirCounting.incidence xs ys distinct hn hk t (fun p hp => (h p (sub hp)).1)
    b pos cut

def room (n D J Z size : ℕ) :=
  cap n D J * Z + (cap n D J)^2 < size

omit [Fintype F] in
theorem regular_lt (Q : F[X][X][X]) (i : ℕ) (p : F[X]) (h : Regular Q i p) :
    i < Q.natDegree := by
  by_contra! le
  apply h.2
  rcases le.eq_or_lt with eq|lt
  · rw [← eq,hasseDeriv_natDegree_eq_C]
    simp [plug]
  rw [hasseDeriv_eq_zero_of_lt_natDegree Q i lt]
  simp [plug]

theorem branch_count (xs f g : Fin n → F) (distinct : Function.Injective xs)
    (hk : 1 < k) (hl : k ≤ L) (hn : L ≤ n)
    (q : VectorP F (k-1) A m B J) (weight : ∀ j, Weight j.1.val Z (q j))
    (hd : d ≤ J) (i : ℕ) (size : room n (k-1) J Z (Fintype.card F))
    (geom : ∀ z, i < (jet (Coeff q z)).natDegree → CurveCover (jet (Coeff q z)) k i (fiber (k-1) J d i))
    (s : Finset (Graph F))
    (info : ∀ r ∈ s, low (k-1) r ∧ L ≤ (common xs f g r).card ∧ branch q i r) :
    s.card * (L-(k-1)) ≤ (n-(k-1))*fiber (k-1) J d i := by
  let D := k-1
  let budget := (n-D)*fiber D J d i
  have pos : 0 < L-D := by omega
  by_contra! fail
  have lt : budget / (L-D) < s.card := (Nat.div_lt_iff_lt_mul pos).mpr fail
  obtain ⟨t,sub,len⟩ := exists_subset_card_eq lt
  have small : t.card ≤ cap n D J := by
    rw [len]
    exact (Nat.succ_le_succ (Nat.div_le_self _ _)).trans (cap_bound hd i)
  obtain ⟨z,inj,regular⟩ := specialize_all q i weight t
    (fun r hr => (info r (sub hr)).2.2) (lt_of_le_of_lt (by gcongr) size)
  have good (p) (hp : p ∈ t.image (fun r => atZ r z)) :
      WhirCounting.Close k L xs (f + z • g) p ∧ Regular (jet (Coeff q z)) i p := by
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hp
    obtain ⟨⟨du,dv⟩,many,_⟩ := info r (sub hr)
    refine ⟨⟨?_,common xs f g r,many,?_⟩,regular r hr⟩
    · have deg : (atZ r z).natDegree ≤ k-1 :=
        natDegree_add_le_of_degree_le du ((natDegree_C_mul_le _ _).trans dv)
      omega
    intro j hj
    obtain ⟨hf,hg⟩ := mem_inter.mp hj
    exact evaluate_graph xs f g r z j ⟨(mem_filter.mp hf).2,(mem_filter.mp hg).2⟩
  obtain ⟨r,hr⟩ := card_pos.mp (show 0 < t.card by rw [len]; exact Nat.succ_pos _)
  have active := regular_lt _ _ _ (regular r hr)
  have count := fixed_count xs _ distinct hk hn _ i _ (geom z active) _ good
  rw [card_image_of_injOn inj,len] at count
  exact Nat.not_succ_le_self _ ((Nat.le_div_iff_mul_le pos).mpr count)

theorem finite_low (F : Type) [Field F] [Fintype F] (D : ℕ) :
    {p : F[X] | p.natDegree ≤ D}.Finite := by
  let f : F[X] → Fin (D+1) → F := fun p i => p.coeff i
  apply Set.Finite.of_finite_image (f := f) (Set.toFinite _)
  intro p hp q hq eq
  change p.natDegree ≤ D at hp
  change q.natDegree ≤ D at hq
  ext i
  by_cases small : i ≤ D
  · exact congrFun eq ⟨i,by omega⟩
  rw [coeff_eq_zero_of_natDegree_lt (by omega),coeff_eq_zero_of_natDegree_lt (by omega)]

/-- Enumerate exactly the eligible affine graphs and the remaining
points. The only geometric input is needed on the latter set. -/
theorem partition (xs f g : Fin n → F) (D A L : ℕ)
    (candidate : Point F → Prop) (solution : Graph F → Prop) :
    ∃ (s : Finset (Point F)) (rs : Finset (Graph F)),
      (∀ r, r ∈ rs ↔ low D r ∧ L ≤ (common xs f g r).card ∧ solution r) ∧
      (∀ p ∈ s, close xs f g D A p ∧ candidate p ∧
        ∀ r, low D r → L ≤ (common xs f g r).card → solution r → ¬ onGraph r p) ∧
      ∀ p, close xs f g D A p → candidate p → p ∈ s ∨ ∃ r ∈ rs, onGraph r p := by
  let base := finite_low F D
  let rs := (base.prod base).toFinset.filter fun r =>
    L ≤ (common xs f g r).card ∧ solution r
  have iffR (r) : r ∈ rs ↔ low D r ∧ L ≤ (common xs f g r).card ∧ solution r := by
    simp only [rs,mem_filter,Set.Finite.mem_toFinset,Set.mem_prod,Set.mem_ofPred_eq,low]
  let s := ((Set.finite_univ (α := F)).prod base).toFinset.filter fun p =>
    close xs f g D A p ∧ candidate p ∧ ¬ ∃ r ∈ rs, onGraph r p
  refine ⟨s,rs,iffR,?_,?_⟩
  · intro p hp
    obtain ⟨a,b,c⟩ := (mem_filter.mp hp).2
    exact ⟨a,b,fun r lo many sol h => c ⟨r,(iffR r).mpr ⟨lo,many,sol⟩,h⟩⟩
  intro p hp cand
  apply or_iff_not_imp_right.mpr
  intro out
  exact mem_filter.mpr ⟨by rw [Set.Finite.mem_toFinset]; exact ⟨Set.mem_univ _,hp.1⟩,hp,cand,out⟩

variable {agr : ℚ}

theorem graphs_count (c : Certificate n k agr) (xs f g : Fin n → F)
    (distinct : Function.Injective xs) (geom : WhirCounting.Geometry F c)
    (size : room n (k-1) c.J c.Z (Fintype.card F))
    (q : VectorP F (k-1) c.A c.m c.B c.J) (weight : ∀ j, Weight j.1.val c.Z (q j))
    (nz : ∀ z, Coeff q z ≠ 0) (hd : d ≤ c.B)
    (hl : k ≤ L) (hn : L ≤ n) (s : Finset (Graph F))
    (info : ∀ r ∈ s, low (k-1) r ∧ L ≤ (common xs f g r).card ∧ ∃ i < d, branch q i r) :
    s.card * (L-(k-1)) ≤ (n-(k-1))*(degrees (k-1) c.J c.Z c.B c.B).1 := by
  let t := fun i => s.filter (branch q i)
  have small : s.card ≤ ∑ i ∈ range c.B, (t i).card := by
    refine (card_le_card (show s ⊆ (range c.B).biUnion t from ?_)).trans card_biUnion_le
    intro r hr
    obtain ⟨i,hi,b⟩ := (info r hr).2.2
    exact mem_biUnion.mpr ⟨i,mem_range.mpr (hi.trans_le hd),mem_filter.mpr ⟨hr,b⟩⟩
  refine (Nat.mul_le_mul_right _ small).trans ?_
  suffices ∀ a ≤ c.B, (∑ i ∈ range a, (t i).card) * (L-(k-1)) ≤
      (n-(k-1))*(degrees (k-1) c.J c.Z c.B a).1 from this c.B le_rfl
  intro a
  induction a with
  | zero => simp [degrees]
  | succ a ih =>
    intro ha
    rw [sum_range_succ,add_mul]
    have h := (numeric c).1.2.2.2.1
    have b := branch_count xs f g distinct c.degree hl hn q weight h a size
      (fun z => geom _ (nz z) a) (t a) (by
        intro r hr
        obtain ⟨mem,sol⟩ := mem_filter.mp hr
        exact ⟨(info r mem).1,(info r mem).2.1,sol⟩)
    exact (Nat.add_le_add (ih (by omega)) b).trans_eq (mul_add _ _ _).symm

/-- The joint geometry only concerns points outside the affine solution
graphs. A graph's eligibility is determined by its equation. -/
def Off (xs f g : Fin n → F) (D A L budget : ℕ)
    (candidate : Point F → Prop) (solution : Graph F → Prop)
    (piece : Finset (Point F) → ℕ → Prop) :=
  ∀ s : Finset (Point F), (∀ p ∈ s, close xs f g D A p ∧ candidate p ∧
    ∀ r, low D r → L ≤ (common xs f g r).card → solution r → ¬ onGraph r p) →
    cover s budget piece

def Tail (xs f g : Fin n → F) (D A b Z : ℕ) (Q : F → F[X][X]) :=
  0 < b → ∃ pre : Finset F, pre.card ≤ (2*b-1)*Z ∧
    Off xs f g D A (D+1) (ordinaryDegree D b Z)
      (fun p => p.1 ∉ pre ∧ (Q p.1).eval p.2 = 0)
      (fun r => ∀ z, (Q z).eval (atZ r z) = 0) (curve xs f g D (D+1))

theorem tail_partition (xs f g : Fin n → F) (D A b Z : ℕ) (Q : F → F[X][X])
    (h : Tail xs f g D A b Z Q) : Ordinary xs f g D A b Z Q := by
  intro pos
  obtain ⟨pre,sz,off⟩ := h pos
  obtain ⟨pts,rs,info,good,all⟩ := partition xs f g D A (D+1)
    (fun p => p.1 ∉ pre ∧ (Q p.1).eval p.2 = 0) (fun r => ∀ z, (Q z).eval (atZ r z) = 0)
  exact ⟨pre,pts,rs,sz,fun p hp => (good p hp).1,off pts good,
    fun r hr => (info r).mp hr,fun p hp out root => all p hp ⟨out,root⟩⟩

def Joint (xs f g : Fin n → F) (q : VectorP F D A m B J) (Z d L : ℕ) :=
  0 < d → Off xs f g D A L (degrees D J Z d d).2
    (fun p => ∃ i < d, Regular (jet (Coeff q p.1)) i p.2)
    (fun r => ∃ i < d, branch q i r) (surface xs f g D L)

def Residual (c : Certificate n k agr) (xs : Fin n → F) :=
  ∀ f g : Fin n → F, ∀ q : VectorP F (k-1) c.A c.m c.B c.J,
    (∀ i, Weight i.1.val c.Z (q i)) →
    (∀ z : F, Coeff q z ≠ 0) →
    ∀ d ≤ c.B, (∀ z, (jet (Coeff q z)).natDegree ≤ d) →
    (∃ bad : Finset F, bad.card ≤ c.Z ∧ ∀ z ∉ bad, headEq q d z ≠ 0) →
    Tail xs f g (k-1) c.A (c.J-d) c.Z (headEq q d) ∧
    Joint xs f g q c.Z d (threshold (k-1) c.A)

local instance (c : Certificate n k agr) (d : ℕ) : Decidable (Reserve c d) := by
  unfold Reserve
  exact Nat.decLe _ _

def reserves (c : Certificate n k agr) : Bool :=
  (List.range c.B).all fun d => decide (Reserve c d)

theorem counted (c : Certificate n k agr) (xs : Fin n → F)
    (distinct : Function.Injective xs) (geom : WhirCounting.Geometry F c)
    (size : room n (k-1) c.J c.Z (Fintype.card F))
    (extra : reserves c = true) (res : Residual c xs) : Counted c xs := by
  intro f g q weight nz d hd top head
  obtain ⟨tail,joint⟩ := res f g q weight nz d hd top head
  let L := threshold (k-1) c.A
  obtain ⟨pts,rs,info,good,all⟩ := partition xs f g (k-1) c.A L
    (fun p => ∃ i < d, Regular (jet (Coeff q p.1)) i p.2)
    (fun r => ∃ i < d, branch q i r)
  have h := (numeric c).1
  have count := graphs_count c xs f g distinct geom size q weight nz hd
    h.2.2.2.2.1 (h.2.2.2.2.2.trans h.2.1) rs (fun r hr => (info r).mp hr)
  refine ⟨tail_partition _ _ _ _ _ _ _ _ tail,pts,rs,fun p hp => (good p hp).1,?_,
    fun r hr => ⟨((info r).mp hr).1,((info r).mp hr).2.1⟩,?_,all⟩
  swap
  · rcases hd.eq_or_lt with eq|lt
    · left
      rw [eq]
      exact count
    simp only [reserves,List.all_eq_true,List.mem_range,decide_eq_true_eq] at extra
    exact Or.inr ⟨extra d lt,count⟩
  by_cases pos : 0 < d
  · exact joint pos pts good
  refine ⟨0,Fin.elim0,Fin.elim0,fun j => Fin.elim0 j,?_,by simp⟩
  intro p hp
  obtain ⟨i,hi,_⟩ := (good p hp).2.1
  omega

open WhirGoldFour (K)
open NativeFields (goldilocksModulus)

def large (c : Certificate n k agr) :=
  room n (k-1) c.J c.Z WhirParameters.goldExt4Size ∧ reserves c = true

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 40000 in
theorem sizes :
    (∀ i, large (main13 i)) ∧ (∀ i, large (main14 i)) ∧
    (∀ i, large (key13 i)) ∧ (∀ i, large (key14 i)) ∧ (∀ i, large (aux14 i)) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals intro i; fin_cases i <;> unfold large room <;> decide +kernel

theorem gold_scalar (c : Certificate n k agr) (xs : Fin n → K)
    (distinct : Function.Injective xs) (size : fits c) (big : large c)
    (limit : c.B ≤ 21) (geom : WhirCounting.Geometry K c) (res : Residual c xs) : ScalarEstimate c xs := by
  apply scalar_of_graphs c xs distinct
  apply graphs_of_counts c xs distinct
    (counted c xs distinct geom (by rw [WhirGoldFour.card]; exact big.1) big.2 res)
  · rw [WhirGoldFour.card]
    exact size
  intro i hi le zero
  exact Nat.not_dvd_of_pos_of_lt hi (show i < goldilocksModulus by unfold goldilocksModulus; omega)
    ((CharP.cast_eq_zero_iff K goldilocksModulus i).mp zero)

end
end FormalProof4FHE.HasteBoots.WhirFiber
