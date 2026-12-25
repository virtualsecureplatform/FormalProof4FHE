module
public import FormalProof4FHE.HasteBoots.WhirAgreement

@[expose] public section
/-! The finite incidence argument behind Lemmas 4.1 and 4.2 of
refs/2026-2056.pdf. The residual hypotheses describe sections by
evaluation equations and by affine witness graphs. -/
namespace FormalProof4FHE.HasteBoots.WhirIncidence

open WhirAgreement WhirClassicalRounds WhirLine WhirInterpolation
open Finset Polynomial
open scoped Classical
noncomputable section

variable {X₀ : Type} {n A D L B d w : ℕ}

def slice (s : Finset X₀) (hit : X₀ → Fin n → Prop) (j : Fin n) :=
  s.filter fun x => hit x j

def fixed (s : Finset X₀) (hit : X₀ → Fin n → Prop) :=
  univ.filter fun j => ∀ x ∈ s, hit x j

def frequent (hit : X₀ → Fin n → Prop) (A : ℕ) (s : Finset X₀) :=
  ∀ x ∈ s, A ≤ (univ.filter (hit x)).card

/-- A proper slice can have a rational degree allowance w / B.
All products are cleared over the naturals. -/
theorem incidence (s : Finset X₀) (hit : X₀ → Fin n → Prop)
    (many : frequent hit A s) (rangeA : A ≤ n)
    (full : (fixed s hit).card ≤ D ∨ s.card * B ≤ w)
    (cuts : ∀ j ∉ fixed s hit, (slice s hit j).card * B ≤ w) :
    s.card * B * (A-D) ≤ (n-D)*w := by
  by_cases low : A ≤ D
  · simp [Nat.sub_eq_zero_of_le low]
  by_cases small : s.card * B ≤ w
  · rw [mul_comm]
    exact Nat.mul_le_mul (by omega) small
  have lim := full.resolve_right small
  let v := fun x j => if hit x j then (1:ℕ) else 0
  have lower : s.card * A ≤ ∑ j, (slice s hit j).card := by
    have h (x) (hx : x ∈ s) : A ≤ ∑ j, v x j := by
      simpa only [v,← sum_filter,sum_const,smul_eq_mul,mul_one] using many x hx
    have total := sum_le_sum h
    rw [sum_const, smul_eq_mul, sum_comm] at total
    simpa only [v,← sum_filter,sum_const,smul_eq_mul,mul_one,slice] using total
  have upper : (∑ j, (slice s hit j).card) * B ≤
      n*w + (fixed s hit).card * (s.card * B - w) := by
    rw [sum_mul]
    calc
      _ ≤ ∑ j, (w + if j ∈ fixed s hit then s.card * B - w else 0) := by
        apply sum_le_sum
        intro j _
        split
        · exact (Nat.mul_le_mul_right _ (card_filter_le _ _)).trans (by omega)
        · exact (cuts j (by assumption)).trans (by omega)
      _ = _ := by rw [sum_add_distrib, ← sum_filter]; simp
  have total := ((Nat.mul_le_mul_right B lower).trans upper).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ lim) _)
  have e : s.card * B = s.card * B - w + w := by omega
  have m : n = n-D + D := by omega
  have a : A = A-D + D := by omega
  nlinarith only [total,congrArg (fun i => i*D) e,
    congrArg (fun i => i*w) m,congrArg (fun i => s.card*B*i) a]

/-- A cover by pieces with an additive degree budget. -/
def cover (s : Finset X₀) (budget : ℕ) (piece : Finset X₀ → ℕ → Prop) :=
  ∃ (r : ℕ) (parts : Fin r → Finset X₀) (cost : Fin r → ℕ),
    (∀ i, parts i ⊆ s ∧ 0 < cost i ∧ piece (parts i) (cost i)) ∧
    (∀ x ∈ s, ∃ i, x ∈ parts i) ∧ ∑ i, cost i ≤ budget

theorem aggregate {s : Finset X₀} {piece : Finset X₀ → ℕ → Prop} {budget a b : ℕ}
    (h : cover s budget piece)
    (each : ∀ t ⊆ s, ∀ c, 0 < c → piece t c → t.card * a ≤ b*c) :
    s.card * a ≤ b*budget := by
  obtain ⟨r,p,c,ok,all,cost⟩ := h
  have sz : s.card ≤ ∑ i, (p i).card := by
    refine (card_le_card (show s ⊆ univ.biUnion p from ?_)).trans card_biUnion_le
    intro x hx
    obtain ⟨i,hi⟩ := all x hx
    exact mem_biUnion.mpr ⟨i,mem_univ _,hi⟩
  refine (Nat.mul_le_mul_right _ sz).trans (le_trans ?_ (Nat.mul_le_mul_left b cost))
  rw [sum_mul,mul_sum]
  exact sum_le_sum fun i _ => each _ (ok i).1 _ (ok i).2.1 (ok i).2.2

variable {F : Type} [Field F]

def cut (hit : X₀ → Fin n → Prop) (s : Finset X₀) (w : ℕ) :=
  ∀ i ∉ fixed s hit, (slice s hit i).card ≤ w

def column (xs f g : Fin n → F) (r : Graph F) (i : Fin n) :=
  r.1.eval (xs i) = f i ∧ r.2.eval (xs i) = g i

def low (D : ℕ) (r : Graph F) := r.1.natDegree ≤ D ∧ r.2.natDegree ≤ D

theorem unique_on (xs y : Fin n → F) (distinct : Function.Injective xs)
    (s : Finset (Fin n)) (size : D < s.card) {p q : F[X]}
    (dp : p.natDegree ≤ D) (dq : q.natDegree ≤ D)
    (hp : ∀ i ∈ s, p.eval (xs i) = y i) (hq : ∀ i ∈ s, q.eval (xs i) = y i) : p = q := by
  by_contra ne
  have h := WhirCounting.intersection (k := D+1) xs y distinct ne
    (Nat.lt_succ_of_le dp) (Nat.lt_succ_of_le dq) s s hp hq
  rw [inter_self] at h
  omega

theorem graph_count (xs f g : Fin n → F) (distinct : Function.Injective xs)
    (graphs : Finset (Graph F)) (bound : L ≤ n)
    (info : ∀ r ∈ graphs, low D r ∧ L ≤ (common xs f g r).card)
    (pieces : cover graphs B (cut (column xs f g))) :
    graphs.card * (L-D) ≤ (n-D)*B := by
  apply aggregate pieces
  intro s sub w pos cuts
  let hit := column xs f g
  have freq : frequent hit L s := by
    intro r hr
    have eq : univ.filter (hit r) = common xs f g r := by
      ext i
      simp [hit,column,common,matchesAt]
    rw [eq]
    exact (info r (sub hr)).2
  have full : (fixed s hit).card ≤ D ∨ s.card * 1 ≤ w := by
    by_cases h : (fixed s hit).card ≤ D
    · exact Or.inl h
    right
    rw [mul_one]
    apply le_trans _ pos
    apply card_le_one.mpr
    intro p hp q hq
    have hp' := (info p (sub hp)).1
    have hq' := (info q (sub hq)).1
    exact Prod.ext
      (unique_on xs f distinct _ (lt_of_not_ge h) hp'.1 hq'.1
        (fun _ hi => ((mem_filter.mp hi).2 p hp).1) (fun _ hi => ((mem_filter.mp hi).2 q hq).1))
      (unique_on xs g distinct _ (lt_of_not_ge h) hp'.2 hq'.2
        (fun _ hi => ((mem_filter.mp hi).2 p hp).2) (fun _ hi => ((mem_filter.mp hi).2 q hq).2))
  simpa only [mul_one] using incidence s hit freq bound full (by simp only [mul_one]; exact cuts)

abbrev Point (F : Type) [Field F] := F × F[X]

def agrees (xs f g : Fin n → F) (p : Point F) (i : Fin n) :=
  p.2.eval (xs i) = (f + p.1 • g) i

def onGraph (r : Graph F) (p : Point F) :=
  p.2 = r.1 + C p.1 * r.2

def lineThrough (a b : Point F) : Graph F :=
  let v := C (b.1-a.1)⁻¹ * (b.2-a.2)
  (a.2 - C a.1 * v,v)

theorem through_low (a b : Point F) (da : a.2.natDegree ≤ D) (db : b.2.natDegree ≤ D) :
    low D (lineThrough a b) := by
  have dv : (lineThrough a b).2.natDegree ≤ D :=
    (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans (max_le db da))
  exact ⟨(natDegree_sub_le _ _).trans (max_le da ((natDegree_C_mul_le _ _).trans dv)),dv⟩

theorem through_column (xs f g : Fin n → F) (a b : Point F) (ne : b.1 ≠ a.1)
    (i : Fin n) (ha : agrees xs f g a i) (hb : agrees xs f g b i) :
    column xs f g (lineThrough a b) i := by
  unfold agrees at ha hb
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at ha hb
  have eq : (lineThrough a b).2.eval (xs i) = g i := by
    simp only [lineThrough,eval_mul,eval_C,eval_sub,hb,ha]
    rw [show f i + b.1*g i - (f i + a.1*g i) = (b.1-a.1)*g i by ring,
      inv_mul_cancel_left₀ (sub_ne_zero.mpr ne)]
  refine ⟨?_,eq⟩
  change (a.2 - C a.1 * (lineThrough a b).2).eval (xs i) = f i
  rw [eval_sub,eval_mul,eval_C,eq,ha,add_sub_cancel_right]

theorem evaluate_graph (xs f g : Fin n → F) (r : Graph F) (z : F) (i : Fin n)
    (c : column xs f g r i) : (r.1 + C z * r.2).eval (xs i) = (f + z • g) i := by
  rw [eval_add,eval_mul,eval_C,c.1,c.2]
  rfl

/-- Any two distinct points sharing more than D evaluation equations
determine one affine graph containing all points satisfying those equations. -/
theorem reconstruct (xs f g : Fin n → F) (distinct : Function.Injective xs)
    (s : Finset (Point F)) (deg : ∀ p ∈ s, p.2.natDegree ≤ D)
    (large : 1 < s.card) (enough : D < (fixed s (agrees xs f g)).card) :
    ∃ r : Graph F, low D r ∧ fixed s (agrees xs f g) ⊆ common xs f g r ∧
      ∀ p ∈ s, onGraph r p := by
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp large
  have hit (p) (hp : p ∈ s) (i) (hi : i ∈ fixed s (agrees xs f g)) :
      agrees xs f g p i := (mem_filter.mp hi).2 p hp
  have diff : b.1 ≠ a.1 := by
    intro h
    apply ne
    refine Prod.ext h.symm (unique_on xs (f + a.1 • g) distinct _ enough (deg a ha)
      (deg b hb) (hit a ha) ?_)
    rw [← h]
    exact hit b hb
  let r := lineThrough a b
  have cols (i) (hi : i ∈ fixed s (agrees xs f g)) : column xs f g r i :=
    through_column xs f g a b diff i (hit a ha i hi) (hit b hb i hi)
  have dr : low D r := through_low a b (deg a ha) (deg b hb)
  refine ⟨r,dr,?_,?_⟩
  · intro i hi
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(cols i hi).1⟩,
      mem_filter.mpr ⟨mem_univ _,(cols i hi).2⟩⟩
  intro p hp
  exact unique_on xs (f + p.1 • g) distinct _ enough (deg p hp)
    ((natDegree_add_le _ _).trans (max_le dr.1 ((natDegree_C_mul_le _ _).trans dr.2)))
    (hit p hp) (fun i hi => evaluate_graph xs f g r p.1 i (cols i hi))

def thin (xs f g : Fin n → F) (D L : ℕ) (s : Finset (Point F)) (w : ℕ) :=
  ∀ r : Graph F, low D r → L ≤ (common xs f g r).card →
    (∀ p ∈ s, onGraph r p) → s.card ≤ w

def curve (xs f g : Fin n → F) (D L : ℕ) (s : Finset (Point F)) (w : ℕ) :=
  thin xs f g D L s w ∧ cut (agrees xs f g) s w

theorem curve_bound (xs f g : Fin n → F) (distinct : Function.Injective xs)
    (s : Finset (Point F)) (deg : ∀ p ∈ s, p.2.natDegree ≤ D)
    (many : frequent (agrees xs f g) A s) (less : D < L) (size : L ≤ A) (bound : A ≤ n)
    (pos : 0 < w) (h : curve xs f g D L s w) :
    s.card * (A-L+1) ≤ (n-L+1)*w := by
  have lim : (fixed s (agrees xs f g)).card ≤ L-1 ∨ s.card * 1 ≤ w := by
    by_cases ok : (fixed s (agrees xs f g)).card ≤ L-1
    · exact Or.inl ok
    right
    rw [mul_one]
    by_cases small : s.card ≤ w
    · exact small
    obtain ⟨r,dr,sub,onR⟩ := reconstruct xs f g distinct s deg (by omega) (by omega)
    exact h.1 r dr (le_trans (by omega) (card_le_card sub)) onR
  have b := incidence s (agrees xs f g) many bound lim (by simp only [mul_one]; exact h.2)
  rwa [mul_one,show A-(L-1) = A-L+1 by omega,show n-(L-1) = n-L+1 by omega] at b

theorem curve_cover_bound (xs f g : Fin n → F) (distinct : Function.Injective xs)
    (s : Finset (Point F)) (deg : ∀ p ∈ s, p.2.natDegree ≤ D)
    (many : frequent (agrees xs f g) A s) (less : D < L) (size : L ≤ A) (bound : A ≤ n)
    (h : cover s w (curve xs f g D L)) : s.card * (A-L+1) ≤ (n-L+1)*w := by
  apply aggregate h
  intro t sub b pos piece
  exact curve_bound xs f g distinct t (fun p hp => deg p (sub hp))
    (fun p hp => many p (sub hp)) less size bound pos piece

/-- A set lying on a graph has at most one point in any proper
agreement slice: two distinct parameters would force common agreement. -/
theorem graph_cut (xs f g : Fin n → F) (s : Finset (Point F))
    (r : Graph F) (all : ∀ p ∈ s, onGraph r p) (pos : 0 < w) :
    cut (agrees xs f g) s w := by
  intro i outside
  have ne : i ∉ common xs f g r := by
    intro hi
    obtain ⟨hf,hg⟩ := mem_inter.mp hi
    apply outside
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro p hp
    unfold agrees
    rw [show p.2 = _ from all p hp]
    exact evaluate_graph xs f g r p.1 i ⟨(mem_filter.mp hf).2,(mem_filter.mp hg).2⟩
  have eval (p) (hp : p ∈ slice s (agrees xs f g) i) :
      (r.1 + C p.1 * r.2).eval (xs i) = (f + p.1 • g) i := by
    rw [← show p.2 = _ from all p (mem_filter.mp hp).1]
    exact (mem_filter.mp hp).2
  refine le_trans (card_le_one.mpr ?_) pos
  intro p hp q hq
  have eq : p.1 = q.1 := by
    by_contra diff
    have a := eval p hp
    have b := eval q hq
    simp only [eval_add,eval_mul,eval_C,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at a b
    have e : (p.1-q.1)*(r.2.eval (xs i)-g i) = 0 := by linear_combination a - b
    have same := sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr diff))
    rw [same] at a
    exact ne (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,add_right_cancel a⟩,
      mem_filter.mpr ⟨mem_univ _,same⟩⟩)
  exact Prod.ext eq ((all p (mem_filter.mp hp).1).trans (by
    rw [eq]; exact (all q (mem_filter.mp hq).1).symm))

def surface (xs f g : Fin n → F) (D L : ℕ) (s : Finset (Point F)) (w : ℕ) :=
  thin xs f g D L s w ∧ ∀ i ∉ fixed s (agrees xs f g),
    cover (slice s (agrees xs f g) i) w (curve xs f g D L)

theorem surface_bound (xs f g : Fin n → F) (distinct : Function.Injective xs)
    (s : Finset (Point F)) (deg : ∀ p ∈ s, p.2.natDegree ≤ D)
    (many : frequent (agrees xs f g) A s) (less : D < L) (size : L ≤ A) (bound : A ≤ n)
    (pos : 0 < w) (h : surface xs f g D L s w) :
    s.card * (A-L+1) * (A-D) ≤ (n-D)*((n-L+1)*w) := by
  have full : (fixed s (agrees xs f g)).card ≤ D ∨ s.card * (A-L+1) ≤ (n-L+1)*w := by
    by_cases enough : D < (fixed s (agrees xs f g)).card
    · right
      by_cases large : 1 < s.card
      · obtain ⟨r,_,_,all⟩ := reconstruct xs f g distinct s deg large enough
        exact curve_bound xs f g distinct s deg many less size bound pos
          ⟨h.1,graph_cut xs f g s r all pos⟩
      rw [mul_comm]
      exact Nat.mul_le_mul (by omega) (by omega)
    exact Or.inl (by omega)
  apply incidence s (agrees xs f g) many bound full
  intro i hi
  exact curve_cover_bound xs f g distinct _ (fun p hp => deg p (mem_filter.mp hp).1)
    (fun p hp => many p (mem_filter.mp hp).1) less size bound (h.2 i hi)

theorem off_count (xs f g : Fin n → F) (distinct : Function.Injective xs)
    (s : Finset (Point F)) (deg : ∀ p ∈ s, p.2.natDegree ≤ D)
    (many : frequent (agrees xs f g) A s) (less : D < L) (size : L ≤ A) (bound : A ≤ n)
    (h : cover s w (surface xs f g D L)) :
    (s.image Prod.fst).card * (A-D) * (A-L+1) ≤ (n-L+1)*(n-D)*w := by
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ card_image_le)).trans ?_
  rw [mul_assoc]
  apply aggregate h
  intro t sub cost pos piece
  have b := surface_bound xs f g distinct t (fun p hp => deg p (sub hp))
    (fun p hp => many p (sub hp)) less size bound pos piece
  rw [← mul_assoc,mul_right_comm,mul_comm (n-L+1) (n-D),mul_assoc (n-D)]
  exact b

def atZ (r : Graph F) (z : F) := r.1 + C z * r.2

variable [Fintype F]

theorem meet_once (a b : Graph F) (ne : a ≠ b) :
    (univ.filter fun z => atZ a z = atZ b z).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  have u := (mem_filter.mp hx).2
  have v := (mem_filter.mp hy).2
  unfold atZ at u v
  by_contra diff
  have e : (C x - C y)*(a.2-b.2) = 0 := by linear_combination u - v
  have same := sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left
    (sub_ne_zero.mpr (C_injective.ne diff)))
  rw [same] at u
  exact ne (Prod.ext (add_right_cancel u) same)

def clashes (p : Graph F × Graph F) :=
  univ.filter fun z => p.1 ≠ p.2 ∧ atZ p.1 z = atZ p.2 z

theorem clashes_card (p : Graph F × Graph F) : (clashes p).card ≤ 1 := by
  by_cases eq : p.1 = p.2
  · simp [clashes,eq]
  refine (card_le_card ?_).trans (meet_once _ _ eq)
  exact fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.2⟩

/-- In a sufficiently large base field there is a specialization
separating any b+1 distinct affine graphs and avoiding the zero fibers.
The ordinary graph count then follows from a univariate root bound. -/
theorem ordinary_graph_count (Q : F → F[X][X]) (bad : Finset F) (b : ℕ)
    (size : bad.card + (b+1)^2 < Fintype.card F)
    (nz : ∀ z ∉ bad, Q z ≠ 0) (deg : ∀ z, (Q z).natDegree ≤ b)
    (graphs : Finset (Graph F))
    (roots : ∀ r ∈ graphs, ∀ z, (Q z).eval (atZ r z) = 0) :
    graphs.card ≤ b := by
  by_contra! h
  obtain ⟨t,sub,len⟩ := exists_subset_card_eq h
  have sz : (bad ∪ (t ×ˢ t).biUnion clashes).card < Fintype.card F := by
    refine lt_of_le_of_lt ((card_union_le _ _).trans (Nat.add_le_add_left
      (card_biUnion_le.trans (sum_le_sum (fun i _ => clashes_card i))) _)) ?_
    rw [sum_const,smul_eq_mul,mul_one,card_product,len,← sq]
    exact size
  have ex : ∃ z, z ∉ bad ∪ (t ×ˢ t).biUnion clashes := by
    by_contra! all
    have eq := eq_univ_of_forall all
    rw [eq,card_univ] at sz
    exact Nat.lt_irrefl _ sz
  obtain ⟨z,hz⟩ := ex
  have pick : z ∉ bad := fun hit => hz (mem_union_left _ hit)
  have inj : Set.InjOn (fun r => atZ r z) t := by
    intro r hr s hs eq
    by_contra diff
    exact hz (mem_union_right _ (mem_biUnion.mpr ⟨(r,s),mem_product.mpr ⟨hr,hs⟩,
      mem_filter.mpr ⟨mem_univ _,diff,eq⟩⟩))
  have bound : (t.image (fun r => atZ r z)).card ≤ b := by
    refine (card_le_degree_of_subset_roots ?_).trans (deg z)
    intro p hp
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hp
    exact (mem_roots (nz z pick)).mpr (roots r (sub hr) z)
  rw [card_image_of_injOn inj,len] at bound
  omega

open WhirCounting (jet)
variable {m J Z : ℕ}

abbrev Coeff (q : VectorP F D A m B J) (z : F) := fun i => (q i).eval z

def headEq (q : VectorP F D A m B J) (d : ℕ) (z : F) :=
  (jet (Coeff q z)).coeff d

omit [Fintype F] in
theorem peak (q : VectorP F D A m B J) (weight : ∀ i, Weight i.1.val Z (q i))
    (nz : ∀ z : F, Coeff q z ≠ 0) :
    ∃ d ≤ B, ∃ bad : Finset F, bad.card ≤ Z ∧
      (∀ z, (jet (Coeff q z)).natDegree ≤ d) ∧
      (∀ z ∉ bad, headEq q d z ≠ 0) := by
  let s := univ.filter fun i => q i ≠ 0
  have ex : s.Nonempty := by
    by_contra empty
    apply nz 0
    funext i
    have eq : q i = 0 := by
      by_contra h
      exact empty ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩
    simp [Coeff,eq]
  obtain ⟨j,hj,top⟩ := exists_max_image s (fun i => i.2.1.1.val) ex
  have nonzero := (mem_filter.mp hj).2
  refine ⟨j.2.1.1.val,by have := j.2.1.1.isLt; omega,
    (q j).roots.toFinset,?_,?_,?_⟩
  · exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
      (by have := weight j nonzero; omega))
  · intro z
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro b hb
    rw [jet,finsetSum_coeff]
    apply sum_eq_zero
    intro i _
    rw [coeff_monomial, Finsupp.single_apply]
    split
    · rename_i h
      have eq : q i = 0 := by
        by_contra ne
        exact (Nat.not_le.mpr hb) (h ▸ top i (mem_filter.mpr ⟨mem_univ _,ne⟩))
      simp [Coeff,eq]
    · rfl
  · intro z out eq
    apply out
    rw [Multiset.mem_toFinset,mem_roots nonzero]
    have h := WhirCounting.recover (Coeff q z) j
    unfold headEq at eq
    rw [eq,coeff_zero,coeff_zero] at h
    exact h.symm

def close (xs f g : Fin n → F) (D A : ℕ) (p : Point F) :=
  p.2.natDegree ≤ D ∧ A ≤ (matchesAt xs (f + p.1 • g) p.2).card

omit [Fintype F] in
theorem frequency (xs f g : Fin n → F) (s : Finset (Point F))
    (h : ∀ p ∈ s, close xs f g D A p) :
    frequent (agrees xs f g) A s := by
  intro p hp
  have eq : univ.filter (agrees xs f g p) = matchesAt xs (f + p.1 • g) p.2 := by
    ext i
    simp [agrees,matchesAt]
  rw [eq]
  exact (h p hp).2

def ordinaryDegree (D b Z : ℕ) :=
  b + Z*(1+(2*D-1)*(2*b-1)+2*(b-(2*D+1)))

/-- Residual order-zero geometry. The slices, rather than the number of
accidental challenges or witness graphs, carry the degree constraints. -/
def Ordinary (xs f g : Fin n → F) (D A b Z : ℕ) (Q : F → F[X][X]) :=
  0 < b → ∃ (pre : Finset F) (pts : Finset (Point F)) (rs : Finset (Graph F)),
    pre.card ≤ (2*b-1)*Z ∧
    (∀ p ∈ pts, close xs f g D A p) ∧
    cover pts (ordinaryDegree D b Z) (curve xs f g D (D+1)) ∧
    (∀ r ∈ rs, low D r ∧ D+1 ≤ (common xs f g r).card ∧ ∀ z, (Q z).eval (atZ r z) = 0) ∧
    ∀ p : Point F, close xs f g D A p → p.1 ∉ pre → (Q p.1).eval p.2 = 0 →
      p ∈ pts ∨ ∃ r ∈ rs, onGraph r p

def explained (xs f g : Fin n → F) (D : ℕ) (p : Point F) :=
  ∃ u v : F[X], u.natDegree ≤ D ∧ v.natDegree ≤ D ∧ p.2 = u + C p.1 * v ∧
    matchesAt xs (f + p.1 • g) p.2 = matchesAt xs f u ∩ matchesAt xs g v

theorem ordinary_bound (xs f g : Fin n → F) (distinct : Function.Injective xs)
    (ha : D < A) (hn : A ≤ n) (b : ℕ) (Q : F → F[X][X]) (bad : Finset F)
    (sz : bad.card ≤ Z) (size : Z + (b+1)^2 < Fintype.card F)
    (nz : ∀ z ∉ bad, Q z ≠ 0) (deg : ∀ z, (Q z).natDegree ≤ b)
    (geom : Ordinary xs f g D A b Z Q) :
    ∃ exc : Finset F, exc.card * (A-D) ≤ ordinaryNumerator n D A b Z ∧
      ∀ p : Point F, close xs f g D A p → p.1 ∉ exc → (Q p.1).eval p.2 = 0 →
        explained xs f g D p := by
  by_cases zero : b = 0
  · subst b
    refine ⟨bad,Nat.mul_le_mul_right _ sz,?_⟩
    intro p _ out root
    have constant := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero (deg p.1))
    rw [constant,eval_C] at root
    exact (nz _ out (constant.trans (by rw [root,map_zero]))).elim
  obtain ⟨pre,pts,rs,bp,info,pieces,good,all⟩ := geom (by omega)
  have count := ordinary_graph_count Q bad b (by omega) nz deg rs (fun r hr => (good r hr).2.2)
  have off := curve_cover_bound xs f g distinct pts (fun p hp => (info p hp).1)
    (frequency xs f g pts info) (Nat.lt_succ_self _) ha hn pieces
  rw [show A-(D+1)+1 = A-D by omega,show n-(D+1)+1 = n-D by omega] at off
  refine ⟨pre ∪ rs.biUnion (errors xs f g) ∪ pts.image Prod.fst,?_,?_⟩
  · have errorsSize : (rs.biUnion (errors xs f g)).card ≤ (n-(D+1))*b := by
      refine card_biUnion_le.trans ((sum_le_sum fun r hr =>
        errors_count xs f g r (good r hr).2.1).trans ?_)
      rw [sum_const,smul_eq_mul,mul_comm]
      exact Nat.mul_le_mul_left _ count
    have h := (card_union_le pre _).trans (Nat.add_le_add bp errorsSize)
    have full := (card_union_le _ (pts.image Prod.fst)).trans (Nat.add_le_add h card_image_le)
    refine (Nat.mul_le_mul_right _ full).trans ?_
    rw [add_mul,ordinaryNumerator,ite_eq_right zero]
    exact Nat.add_le_add_left off _
  intro p hp out root
  simp only [mem_union,not_or] at out
  rcases all p hp out.1.1 root with h|⟨r,hr,e⟩
  · exact (out.2 (mem_image_of_mem _ h)).elim
  have no : p.1 ∉ errors xs f g r := fun hit => out.1.2 (mem_biUnion.mpr ⟨r,hr,hit⟩)
  refine ⟨r.1,r.2,(good r hr).1.1,(good r hr).1.2,e,?_⟩
  rw [show p.2 = _ from e]
  exact exact_graph xs f g r p.1 no

/-- The graph estimate can come from column slices or from
specializing the derivative equation at a single challenge. -/
def RegularData (xs f g : Fin n → F) (q : VectorP F D A m B J) (Z d L : ℕ)
    (bound : Finset (Graph F) → ℕ → Prop) :=
  ∃ (pts : Finset (Point F)) (rs : Finset (Graph F)),
    (∀ p ∈ pts, close xs f g D A p) ∧
    cover pts (degrees D J Z d d).2 (surface xs f g D L) ∧
    (∀ r ∈ rs, low D r ∧ L ≤ (common xs f g r).card) ∧
    bound rs (degrees D J Z d d).1 ∧
    ∀ p : Point F, close xs f g D A p →
      (∃ i < d, WhirCounting.Regular (jet (Coeff q p.1)) i p.2) →
      p ∈ pts ∨ ∃ r ∈ rs, onGraph r p

def RegularPieces (xs f g : Fin n → F) (q : VectorP F D A m B J) (Z d L : ℕ) :=
  RegularData xs f g q Z d L (fun rs w => cover rs w (cut (column xs f g)))

variable {k : ℕ} {agr : ℚ}

def Requirements (c : Certificate n k agr) (xs : Fin n → F)
    (bound : (Fin n → F) → (Fin n → F) → ℕ → Finset (Graph F) → ℕ → Prop) :=
  ∀ f g : Fin n → F, ∀ q : VectorP F (k-1) c.A c.m c.B c.J,
    (∀ i, Weight i.1.val c.Z (q i)) →
    (∀ z : F, Coeff q z ≠ 0) →
    ∀ d ≤ c.B, (∀ z, (jet (Coeff q z)).natDegree ≤ d) →
    (∃ bad : Finset F, bad.card ≤ c.Z ∧ ∀ z ∉ bad, headEq q d z ≠ 0) →
    Ordinary xs f g (k-1) c.A (c.J-d) c.Z (headEq q d) ∧
    RegularData xs f g q c.Z d (threshold (k-1) c.A) (bound f g d)

def Sections (c : Certificate n k agr) (xs : Fin n → F) :=
  Requirements c xs (fun f g _ rs w => cover rs w (cut (column xs f g)))

/-- If the actual derivative order is smaller than B, unused
joint degree can absorb the preliminary exceptions. This allows
the fixed-word graph estimate to use the original order B. -/
def Reserve (c : Certificate n k agr) (d : ℕ) :=
  let D := k-1
  let L := threshold D c.A
  ordinaryNumerator n D c.A (c.J-d) c.Z * (c.A-L+1) +
    (n-L+1)*(n-D)*(degrees D c.J c.Z d d).2 ≤
    (n-L+1)*(n-D)*(degrees D c.J c.Z c.B c.B).2

def Counted (c : Certificate n k agr) (xs : Fin n → F) :=
  Requirements c xs (fun _ _ d rs w =>
    rs.card * (threshold (k-1) c.A - (k-1)) ≤ (n-(k-1))*w ∨
    Reserve c d ∧ rs.card * (threshold (k-1) c.A - (k-1)) ≤
      (n-(k-1))*(degrees (k-1) c.J c.Z c.B c.B).1)

omit [Fintype F] in
theorem allocate {T : Type} (c : Certificate n k agr) (d : ℕ) (hd : d ≤ c.B)
    (pre off : Finset T) (r : ℕ)
    (bp : pre.card * (c.A-(k-1)) ≤ ordinaryNumerator n (k-1) c.A (c.J-d) c.Z)
    (bo : off.card * (c.A-(k-1)) * (c.A-threshold (k-1) c.A+1) ≤
      (n-threshold (k-1) c.A+1)*(n-(k-1))*(degrees (k-1) c.J c.Z d d).2)
    (br : r * (threshold (k-1) c.A - (k-1)) ≤ (n-(k-1))*(degrees (k-1) c.J c.Z d d).1 ∨
      Reserve c d ∧ r * (threshold (k-1) c.A - (k-1)) ≤
        (n-(k-1))*(degrees (k-1) c.J c.Z c.B c.B).1) :
    let D := k-1
    let L := threshold D c.A
    ∃ e ≤ c.B, ∃ a b : Finset T,
      a.card * (c.A-D) ≤ ordinaryNumerator n D c.A (c.J-e) c.Z ∧
      b.card * (c.A-D) * (c.A-L+1) ≤ (n-L+1)*(n-D)*(degrees D c.J c.Z e e).2 ∧
      r * (L-D) ≤ (n-D)*(degrees D c.J c.Z e e).1 ∧
      ∀ z, z ∉ a → z ∉ b → z ∉ pre ∧ z ∉ off := by
  rcases br with h|⟨room,h⟩
  · exact ⟨d,hd,pre,off,bp,bo,h,fun _ x y => ⟨x,y⟩⟩
  refine ⟨c.B,le_rfl,∅,pre ∪ off,by simp,?_,h,fun z _ hz => by simpa using hz⟩
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (card_union_le pre off))).trans ?_
  rw [add_mul,add_mul]
  exact (Nat.add_le_add (Nat.mul_le_mul_right _ bp) bo).trans room

omit [Fintype F] in
theorem split (q : VectorP F D A m B J) (z : F) (p : F[X])
    (top : (jet (Coeff q z)).natDegree ≤ d)
    (char : ∀ i : ℕ, 0 < i → i ≤ d → (i : F) ≠ 0)
    (solution : specialize (Coeff q z) 1 p = 0) :
    (headEq q d z).eval p = 0 ∨ ∃ i < d, WhirCounting.Regular (jet (Coeff q z)) i p := by
  rcases top.lt_or_eq with small|eq
  · left
    rw [headEq,coeff_eq_zero_of_natDegree_lt small,eval_zero]
  have root : WhirCounting.plug (jet (Coeff q z)) p = 0 := by
    rw [WhirCounting.bridge,solution]
  rcases WhirCounting.stage _ p root (fun i hi le => char i hi (le.trans top)) with h|h
  · left
    rw [headEq,← eq]
    exact h
  · exact Or.inr (by rw [← eq]; exact h)

theorem graphs_of_counts (c : Certificate n k agr) (xs : Fin n → F)
    (distinct : Function.Injective xs) (geom : Counted c xs)
    (size : c.Z + (c.J+1)^2 < Fintype.card F)
    (char : ∀ i : ℕ, 0 < i → i ≤ c.B → (i : F) ≠ 0) :
    GraphEstimate c xs := by
  intro f g q weight nz
  obtain ⟨d,hd,bad,sz,top,nzHead⟩ := peak q weight nz
  obtain ⟨ordinary,regular⟩ := geom f g q weight nz d hd top ⟨bad,sz,nzHead⟩
  have h := (WhirClassicalRounds.numeric c).1
  have hk := c.degree
  have hdeg (z) : (headEq q d z).natDegree ≤ c.J-d :=
    (WhirCounting.bounds (Coeff q z) (nz z)).2.2 d
  have fits : c.Z + (c.J-d+1)^2 < Fintype.card F := by
    refine lt_of_le_of_lt ?_ size
    gcongr
    omega
  obtain ⟨pre,bp,ord⟩ := ordinary_bound xs f g distinct (show k-1 < c.A by omega)
    h.2.1 (c.J-d) (headEq q d) bad sz fits nzHead hdeg ordinary
  obtain ⟨pts,rs,info,joint,good,fiber,all⟩ := regular
  have b := off_count xs f g distinct pts (fun p hp => (info p hp).1)
    (frequency xs f g pts info) (show k-1 < threshold (k-1) c.A by omega)
    h.2.2.2.2.2 h.2.1 joint
  obtain ⟨e,he,a,u,ba,bu,l,keep⟩ := allocate c d hd pre (pts.image Prod.fst) rs.card bp b fiber
  refine ⟨e,he,a,u,rs,ba,bu,l,fun r hr =>
    ⟨(good r hr).1.1,(good r hr).1.2,(good r hr).2⟩,?_⟩
  intro z ha hu p dp count solution
  obtain ⟨out,off⟩ := keep z ha hu
  have cp : close xs f g (k-1) c.A (z,p) := ⟨dp,count⟩
  rcases split q z p (top z) (fun i hi le => char i hi (le.trans hd)) solution with tail|reg
  · exact Or.inl (ord _ cp out tail)
  rcases all _ cp reg with mem|⟨r,hr,eq⟩
  · exact (off (mem_image_of_mem _ mem)).elim
  exact Or.inr ⟨r,hr,eq⟩

theorem graphs_of_sections (c : Certificate n k agr) (xs : Fin n → F)
    (distinct : Function.Injective xs) (geom : Sections c xs)
    (size : c.Z + (c.J+1)^2 < Fintype.card F)
    (char : ∀ i : ℕ, 0 < i → i ≤ c.B → (i : F) ≠ 0) :
    GraphEstimate c xs := by
  apply graphs_of_counts c xs distinct _ size char
  intro f g q weight nz d hd top head
  obtain ⟨ord,pts,rs,info,joint,good,fiber,all⟩ := geom f g q weight nz d hd top head
  have h := (WhirClassicalRounds.numeric c).1
  exact ⟨ord,pts,rs,info,joint,good,
    Or.inl (graph_count xs f g distinct rs (h.2.2.2.2.2.trans h.2.1) good fiber),all⟩

open WhirGoldFour (K)
open NativeFields (goldilocksModulus)

def fits (c : Certificate n k agr) := c.Z + (c.J+1)^2 < WhirParameters.goldExt4Size

set_option maxRecDepth 40000 in
theorem sizes :
    (∀ i, fits (main13 i)) ∧ (∀ i, fits (main14 i)) ∧
    (∀ i, fits (key13 i)) ∧ (∀ i, fits (key14 i)) ∧ (∀ i, fits (aux14 i)) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals intro i; fin_cases i <;> unfold fits <;> decide +kernel

theorem gold_scalar (c : Certificate n k agr) (xs : Fin n → K)
    (distinct : Function.Injective xs) (size : fits c) (limit : c.B ≤ 21)
    (geom : Sections c xs) : ScalarEstimate c xs := by
  apply scalar_of_graphs c xs distinct
  apply graphs_of_sections c xs distinct geom
  · rw [WhirGoldFour.card]
    exact size
  intro i hi le zero
  exact Nat.not_dvd_of_pos_of_lt hi (show i < goldilocksModulus by unfold goldilocksModulus; omega)
    ((CharP.cast_eq_zero_iff K goldilocksModulus i).mp zero)

end
end FormalProof4FHE.HasteBoots.WhirIncidence
