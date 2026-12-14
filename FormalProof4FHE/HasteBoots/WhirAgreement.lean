module
public import FormalProof4FHE.HasteBoots.WhirCounting
public import FormalProof4FHE.HasteBoots.WhirGoldFour

@[expose] public section
/-! Line, interleaved and affine mutual agreement, following Sections
6.1–6.3 of refs/2026-2056.pdf. The submodules encode agreement on a
specified set of positions. Quantification over positions stays inside
the bad event, so one exceptional set works for all witnesses. -/
namespace FormalProof4FHE.HasteBoots.WhirAgreement
open Finset
open scoped Classical
noncomputable section

variable {F W V I : Type} [Field F] [AddCommGroup W] [Module F W]
    [AddCommGroup V] [Module F V]

def fails (C : I → Submodule F W) (f g : W) (z : F) : Prop :=
  ∃ i, f + z • g ∈ C i ∧ g ∉ C i

variable [Fintype F] [Fintype V]

def Line (C : I → Submodule F W) (E : ℕ) :=
  ∀ f g : W, (univ.filter (fails C f g)).card ≤ E

/-- Each translate of a proper subspace along a direction outside it
is disjoint from the others. -/
theorem kernel (L : V →ₗ[F] W) (U : Submodule F W) (proper : ∃ x, L x ∉ U) :
    (univ.filter fun v => L v ∈ U).card * Fintype.card F ≤ Fintype.card V := by
  obtain ⟨x,hx⟩ := proper
  let s := univ.filter fun v => L v ∈ U
  let shift : ↥s × F → V := fun p => p.1.val + p.2 • x
  have inj : Function.Injective shift := by
    rintro ⟨⟨v,hv⟩,a⟩ ⟨⟨w,hw⟩,b⟩ h
    change v + a • x = w + b • x at h
    have eq : (a-b) • x = w-v := by
      rw [sub_smul]
      rw [sub_eq_sub_iff_add_eq_add,add_comm _ v, h,add_comm]
    have e : a = b := by
      by_contra ne
      apply hx
      have sub : L (w-v) ∈ U := by
        rw [map_sub]
        exact U.sub_mem (mem_filter.mp hw).2 (mem_filter.mp hv).2
      rw [← eq,map_smul] at sub
      simpa only [inv_smul_smul₀ (sub_ne_zero.mpr ne)] using U.smul_mem (a-b)⁻¹ sub
    subst b
    have vw := add_right_cancel h
    subst w
    rfl
  simpa only [Fintype.card_prod,Fintype.card_coe] using Fintype.card_le_of_injective shift inj


/-- A union of at most q proper kernels cannot exhaust V. Removing
the shared zero is necessary when there are exactly q kernels. -/
theorem avoid {T : Type} (s : Finset T) (size : s.card ≤ Fintype.card F)
    (L : T → V →ₗ[F] W) (U : T → Submodule F W)
    (proper : ∀ t ∈ s, ∃ x, L t x ∉ U t) :
    ∃ x, ∀ t ∈ s, L t x ∉ U t := by
  by_cases empty : s = ∅
  · exact ⟨0,by simp [empty]⟩
  let K := fun t => (univ.filter fun v => L t v ∈ U t).erase 0
  have b (t) (ht : t ∈ s) :
      (K t).card * Fintype.card F + Fintype.card F ≤ Fintype.card V := by
    have eq : (K t).card + 1 = (univ.filter fun v => L t v ∈ U t).card :=
      card_erase_add_one (by simp)
    have h := kernel (L t) (U t) (proper t ht)
    rw [← eq,add_mul,one_mul] at h
    exact h
  obtain ⟨j,hj⟩ := nonempty_iff_ne_empty.mpr empty
  obtain ⟨t,ht,big⟩ := exists_max_image s (fun t => (K t).card) ⟨j,hj⟩
  by_contra! no
  have cover : (univ : Finset V) ⊆ insert 0 (s.biUnion K) := by
    intro v _
    by_cases z : v = 0
    · simp [z]
    obtain ⟨i,hi,mem⟩ := no v
    exact mem_insert_of_mem (mem_biUnion.mpr ⟨i,hi,mem_erase.mpr ⟨z,mem_filter.mpr ⟨mem_univ _,mem⟩⟩⟩)
  have bound : (s.biUnion K).card ≤ (K t).card * Fintype.card F := by
    refine card_biUnion_le.trans ((sum_le_sum big).trans ?_)
    rw [sum_const,smul_eq_mul,mul_comm]
    exact Nat.mul_le_mul_left _ size
  have h := (card_le_card cover).trans (card_insert_le _ _)
  rw [card_univ] at h
  have := b t ht
  have := Fintype.one_lt_card (α := F)
  omega

/-- A single scalar projection witnesses all bad challenges, even
when a different set of columns is selected at every challenge. -/
def interBad (C : I → Submodule F W) (f g : V →ₗ[F] W) (z : F) :=
  ∃ i, (∀ v, f v + z • g v ∈ C i) ∧ ∃ v, g v ∉ C i

theorem interleaved {C : I → Submodule F W} {E : ℕ} (line : Line C E)
    (f g : V →ₗ[F] W) :
    (univ.filter (interBad C f g)).card ≤ E := by
  let s := univ.filter (interBad C f g)
  have wit (z : ↥s) := (mem_filter.mp z.property).2
  unfold interBad at wit
  choose i good bad using wit
  have size : (univ : Finset ↥s).card ≤ Fintype.card F := by
    rw [card_univ,Fintype.card_coe]
    exact card_le_univ _
  obtain ⟨v,hv⟩ := avoid univ size (fun _ => g) (fun z => C (i z)) (fun z _ => bad z)
  refine (card_le_card ?_).trans (line (f v) (g v))
  intro z hz
  let a : ↥s := ⟨z,hz⟩
  exact mem_filter.mpr ⟨mem_univ _,i a,good a v,hv a (mem_univ _)⟩

def affineBad (C : I → Submodule F W) (a : W) (L : V →ₗ[F] W) (t : V) :=
  ∃ i, a + L t ∈ C i ∧ ∃ x, L x ∉ C i

def witness (C : I → Submodule F W) (a : W) (L : V →ₗ[F] W) (t v : V) :=
  ∃ i, a + L t ∈ C i ∧ L v ∉ C i

theorem mass (C : I → Submodule F W) (a : W) (L : V →ₗ[F] W) (t : V)
    (bad : affineBad C a L t) :
    Fintype.card V * (Fintype.card F - 1) ≤
      (∑ v, if witness C a L t v then (1:ℕ) else 0) * Fintype.card F := by
  obtain ⟨i,mem,out⟩ := bad
  have b := kernel L (C i) out
  have eq := card_filter_add_card_filter_not (s := univ) (fun v => L v ∈ C i)
  rw [card_univ] at eq
  have sub : (univ.filter fun v => L v ∉ C i).card ≤
      ∑ v, if witness C a L t v then (1:ℕ) else 0 := by
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
    exact card_le_card fun v h => mem_filter.mpr ⟨mem_univ _,i,mem,(mem_filter.mp h).2⟩
  rw [Nat.mul_sub,mul_one]
  have eq' := congrArg (fun n => n * Fintype.card F) eq
  rw [add_mul] at eq'
  have := Nat.mul_le_mul_right (Fintype.card F) sub
  omega

theorem along {C : I → Submodule F W} {E : ℕ} (line : Line C E)
    (a : W) (L : V →ₗ[F] W) (v : V) :
    (∑ t, if witness C a L t v then (1:ℕ) else 0) * Fintype.card F ≤
      Fintype.card V * E := by
  let w := fun t => if witness C a L t v then (1:ℕ) else 0
  have shift (z : F) : ∑ t, w (t + z • v) = ∑ t, w t :=
    Equiv.sum_comp (Equiv.addRight (z • v)) w
  have bound (t : V) : ∑ z : F, w (t + z • v) ≤ E := by
    unfold w
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
    refine (card_le_card ?_).trans (line (a + L t) (L v))
    intro z hz
    obtain ⟨i,h,ne⟩ := (mem_filter.mp hz).2
    rw [map_add,map_smul,← add_assoc] at h
    exact mem_filter.mpr ⟨mem_univ _,i,h,ne⟩
  have h := sum_le_sum (s := univ) (fun t _ => bound t)
  rw [sum_comm] at h
  simp only [shift,sum_const,card_univ,smul_eq_mul] at h
  rw [mul_comm]
  exact h

/-- Lemma 6.2 with denominators cleared. The loss is q/(q-1),
independent of how many row coefficients are sampled. -/
theorem affine {C : I → Submodule F W} {E : ℕ} (line : Line C E)
    (a : W) (L : V →ₗ[F] W) :
    (univ.filter (affineBad C a L)).card * (Fintype.card F-1) ≤ Fintype.card V * E := by
  let w := fun t v => if witness C a L t v then (1:ℕ) else 0
  have lower (t : V) :
      (if affineBad C a L t then Fintype.card V * (Fintype.card F-1) else 0) ≤
      (∑ v, w t v) * Fintype.card F := by
    split
    · exact mass C a L t (by assumption)
    · exact Nat.zero_le _
  have h := sum_le_sum (s := univ) (fun t _ => lower t)
  rw [← sum_filter,sum_const,smul_eq_mul,← sum_mul,sum_comm,sum_mul] at h
  have top := sum_le_sum (s := univ) (fun v _ => along line a L v)
  rw [sum_const,smul_eq_mul,card_univ] at top
  apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := V))
  rw [← mul_assoc,mul_comm (Fintype.card V),mul_assoc]
  exact h.trans top

variable {R : Type} [Fintype R]

/-- Row weights used by the two LiftWHIR row-fold loops. -/
def mix (rows : R → W) : (R → F) →ₗ[F] W where
  toFun v := ∑ j, v j • rows j
  map_add' x y := by simp [add_smul,sum_add_distrib]
  map_smul' z v := by simp [Finset.smul_sum,mul_smul]

omit [Fintype F] in
theorem single (rows : R → W) (j : R) :
    mix (F := F) rows (Pi.single j 1) = rows j := by
  simp [mix,Pi.single_apply,ite_smul]

omit [Fintype F] in
theorem combination (U : Submodule F W) (rows : R → W) (t : R → F)
    (allRows : ∀ j, rows j ∈ U) : mix rows t ∈ U :=
  U.sum_mem (fun j _ => U.smul_mem (t j) (allRows j))

def rowBad (C : I → Submodule F W) (a : W) (rows : R → W) (t : R → F) :=
  ∃ i, a + mix rows t ∈ C i ∧ (a ∉ C i ∨ ∃ j, rows j ∉ C i)

theorem rows_bound {C : I → Submodule F W} {E : ℕ} (line : Line C E)
    (a : W) (rows : R → W) :
    (univ.filter (rowBad C a rows)).card * (Fintype.card F-1) ≤
      Fintype.card (R → F) * E := by
  refine (Nat.mul_le_mul_right _ (card_le_card ?_)).trans (affine line a (mix rows))
  intro t ht
  obtain ⟨i,h,ne⟩ := (mem_filter.mp ht).2
  refine mem_filter.mpr ⟨mem_univ _,i,h,?_⟩
  by_contra! all
  apply ne.elim
  · intro ha
    exact ha (by simpa using (C i).sub_mem h (all t))
  · rintro ⟨j,hj⟩
    exact hj (by simpa only [single] using all (Pi.single j 1))

def layerBad (C : I → Submodule F W) (f g : R → W) (z : F) :=
  ∃ i, (∀ j, f j + z • g j ∈ C i) ∧ ∃ j, g j ∉ C i

theorem layer_bound {C : I → Submodule F W} {E : ℕ} (line : Line C E)
    (f g : R → W) : (univ.filter (layerBad C f g)).card ≤ E := by
  refine (card_le_card ?_).trans (interleaved line (mix f) (mix g))
  intro z hz
  obtain ⟨i,h,j,ne⟩ := (mem_filter.mp hz).2
  refine mem_filter.mpr ⟨mem_univ _,i,?_,Pi.single j 1,by simpa only [single]⟩
  intro t
  have hit := combination (C i) (fun j => f j + z • g j) t h
  simp only [mix,LinearMap.coe_mk, AddHom.coe_mk,smul_add,smul_comm _ z,sum_add_distrib,
    ← Finset.smul_sum] at hit ⊢
  exact hit

abbrev Cube (h : ℕ) := Fin h → Bool

def base {h : ℕ} (f : Cube (h+1) → W) (j : Cube h) := f (Fin.cons false j)
def delta {h : ℕ} (f : Cube (h+1) → W) (j : Cube h) :=
  f (Fin.cons true j) - base f j

def reduce {h : ℕ} (f : Cube (h+1) → W) (z : F) (j : Cube h) :=
  base f j + z • delta f j

def tensor : (h : ℕ) → (Cube h → W) → (Fin h → F) → W
  | 0, f, _ => f Fin.elim0
  | h+1, f, α => tensor h (reduce f (α 0)) (Fin.tail α)

def tensorBad (C : I → Submodule F W) (h : ℕ) (f : Cube h → W) :=
  univ.filter fun α : Fin h → F =>
    ∃ i, tensor h f α ∈ C i ∧ ∃ j, f j ∉ C i

theorem descend (C : I → Submodule F W) {h : ℕ} (f : Cube (h+1) → W)
    (α : Fin (h+1) → F) (ha : α ∈ tensorBad C (h+1) f)
    (ok : ¬ layerBad C (base f) (delta f) (α 0)) :
    Fin.tail α ∈ tensorBad C h (reduce f (α 0)) := by
  obtain ⟨i,hi,j,hj⟩ := (mem_filter.mp ha).2
  refine mem_filter.mpr ⟨mem_univ _,i,hi,?_⟩
  by_contra! all
  have d (k : Cube h) : delta f k ∈ C i := by
    by_contra miss
    exact ok ⟨i,all,k,miss⟩
  have b (k : Cube h) : base f k ∈ C i := by
    simpa only [reduce,add_sub_cancel_right] using
      (C i).sub_mem (all k) ((C i).smul_mem (α 0) (d k))
  apply hj
  rw [← Fin.cons_self_tail j]
  cases j 0 with
  | false => exact b _
  | true => simpa only [delta,sub_add_cancel] using (C i).add_mem (d (Fin.tail j)) (b (Fin.tail j))

/-- One shared field element per layer, with h times the scalar bound
over the whole h-dimensional challenge space. -/
theorem tensor_bound {C : I → Submodule F W} {E : ℕ} (line : Line C E)
    (h : ℕ) (f : Cube h → W) :
    (tensorBad C h f).card * Fintype.card F ≤ h * E * Fintype.card F ^ h := by
  induction h with
  | zero =>
    have empty : tensorBad C 0 f = ∅ := by
      apply eq_empty_of_forall_notMem
      intro α ha
      obtain ⟨i,hi,j,hj⟩ := (mem_filter.mp ha).2
      rw [Subsingleton.elim j Fin.elim0] at hj
      exact hj hi
    simp [empty]
  | succ h ih =>
    let P := univ.filter (layerBad C (base f) (delta f))
    let bad := P ×ˢ (univ : Finset (Fin h → F))
    let rest := fun z : F => (tensorBad C h (reduce f z)).image
      (fun v => (Fin.cons z v : Fin (h+1) → F))
    have sub : tensorBad C (h+1) f ⊆
        bad.image (fun p => (Fin.cons p.1 p.2 : Fin (h+1) → F)) ∪ univ.biUnion rest := by
      intro α ha
      by_cases e : layerBad C (base f) (delta f) (α 0)
      · exact mem_union_left _ (mem_image.mpr ⟨(α 0,Fin.tail α),mem_product.mpr
          ⟨mem_filter.mpr ⟨mem_univ _,e⟩,mem_univ _⟩,Fin.cons_self_tail α⟩)
      · exact mem_union_right _ (mem_biUnion.mpr ⟨α 0,mem_univ _,
          mem_image.mpr ⟨Fin.tail α,descend C f α ha e,Fin.cons_self_tail α⟩⟩)
    have count := (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add card_image_le card_biUnion_le))
    refine (Nat.mul_le_mul_right _ count).trans ?_
    have b : bad.card ≤ E * Fintype.card F ^ h := by
      unfold bad
      rw [card_product,card_univ,Fintype.card_fun,Fintype.card_fin]
      exact Nat.mul_le_mul_right _ (layer_bound line _ _)
    have r (z : F) : (rest z).card * Fintype.card F ≤ h * E * Fintype.card F ^ h :=
      (Nat.mul_le_mul_right _ card_image_le).trans (ih (reduce f z))
    rw [add_mul,sum_mul]
    refine (Nat.add_le_add (Nat.mul_le_mul_right _ b)
      (sum_le_sum (fun z _ => r z))).trans_eq ?_
    rw [sum_const,card_univ,smul_eq_mul,pow_succ]
    ring

open Polynomial
variable {n D A : ℕ}

abbrev Positions (n A : ℕ) := {s : Finset (Fin n) // A ≤ s.card}

def code (xs : Fin n → F) (D A : ℕ) (s : Positions n A) : Submodule F (Fin n → F) where
  carrier := {y | ∃ p : F[X], p.natDegree ≤ D ∧ ∀ i ∈ s.val, p.eval (xs i) = y i}
  zero_mem' := ⟨0,by simp,by simp⟩
  add_mem' := by
    rintro f g ⟨p,hp,sp⟩ ⟨q,hq,sq⟩
    refine ⟨p+q,(natDegree_add_le _ _).trans (max_le hp hq),?_⟩
    intro i hi
    rw [eval_add,sp i hi,sq i hi]
    rfl
  smul_mem' := by
    rintro z f ⟨p,hp,sp⟩
    refine ⟨C z * p,(natDegree_C_mul_le _ _).trans hp,?_⟩
    intro i hi
    rw [eval_mul,eval_C,sp i hi]
    rfl

def matchesAt (xs y : Fin n → F) (p : F[X]) :=
  univ.filter fun i => p.eval (xs i) = y i

def Full (xs : Fin n → F) (D A : ℕ) (f g : Fin n → F) (z : F) :=
  ∀ p : F[X], p.natDegree ≤ D → A ≤ (matchesAt xs (f + z • g) p).card →
    ∃ u v : F[X], u.natDegree ≤ D ∧ v.natDegree ≤ D ∧ p = u + C z * v ∧
      matchesAt xs (f + z • g) p = matchesAt xs f u ∩ matchesAt xs g v

theorem line_of_full {xs : Fin n → F} {E : ℕ}
    (full : ∀ f g, ∃ exceptional : Finset F, exceptional.card ≤ E ∧
      ∀ z ∉ exceptional, Full xs D A f g z) :
    Line (code xs D A) E := by
  intro f g
  obtain ⟨exc,sz,ok⟩ := full f g
  refine (card_le_card ?_).trans sz
  intro z hz
  obtain ⟨s,⟨p,degree,onS⟩,bad⟩ := (mem_filter.mp hz).2
  have sub : s.val ⊆ matchesAt xs (f + z • g) p :=
    fun i hi => mem_filter.mpr ⟨mem_univ _,onS i hi⟩
  by_contra out
  obtain ⟨u,v,_,dv,_,eq⟩ := ok z out p degree (s.property.trans (card_le_card sub))
  rw [eq] at sub
  exact bad ⟨v,dv,fun i hi => (mem_filter.mp (mem_inter.mp (sub hi)).2).2⟩

omit [Fintype F] in
theorem identified (xs y : Fin n → F) (distinct : Function.Injective xs)
    (p q : F[X]) (dp : p.natDegree ≤ D) (dq : q.natDegree ≤ D)
    (size : D < (matchesAt xs y p).card) (agree : ∀ i ∈ matchesAt xs y p, q.eval (xs i) = y i) :
    p = q := by
  by_contra ne
  have bound := WhirCounting.intersection (k := D+1) xs y distinct ne
    (Nat.lt_succ_of_le dp) (Nat.lt_succ_of_le dq) (matchesAt xs y p) (matchesAt xs y p)
    (fun _ hi => (mem_filter.mp hi).2) agree
  rw [inter_self] at bound
  omega

/- One exceptional set for all polynomial candidates. The exact agreement
set of every close fold is the simultaneous agreement set of its rows. -/
omit [Fintype F] in
theorem affine_full (xs a : Fin n → F) (rows : R → Fin n → F)
    (distinct : Function.Injective xs) (threshold : D < A)
    (t : R → F) (ok : ¬ rowBad (code xs D A) a rows t)
    (p : F[X]) (dp : p.natDegree ≤ D) (size : A ≤ (matchesAt xs (a + mix rows t) p).card) :
    ∃ b : F[X], ∃ u : R → F[X], b.natDegree ≤ D ∧ (∀ j, (u j).natDegree ≤ D) ∧
      p = b + mix u t ∧
      ∀ i, i ∈ matchesAt xs (a + mix rows t) p ↔
        b.eval (xs i) = a i ∧ ∀ j, (u j).eval (xs i) = rows j i := by
  let s : Positions n A := ⟨_,size⟩
  have hit : a + mix rows t ∈ code xs D A s :=
    ⟨p,dp,fun _ hi => (mem_filter.mp hi).2⟩
  have baseOK : a ∈ code xs D A s := by
    by_contra h
    exact ok ⟨s,hit,Or.inl h⟩
  have each (j : R) : rows j ∈ code xs D A s := by
    by_contra h
    exact ok ⟨s,hit,Or.inr ⟨j,h⟩⟩
  obtain ⟨b,db,sb⟩ := baseOK
  have ex (j : R) : ∃ q : F[X], q.natDegree ≤ D ∧ ∀ i ∈ s.val, q.eval (xs i) = rows j i := each j
  choose u du su using ex
  have degree : (b + mix u t).natDegree ≤ D := by
    apply (natDegree_add_le _ _).trans
    exact max_le db (natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_smul_le _ _).trans (du j))
  have eval (i : Fin n) (hb : b.eval (xs i) = a i) (hu : ∀ j, (u j).eval (xs i) = rows j i) :
      (b + mix u t).eval (xs i) = (a + mix rows t) i := by
    simp only [mix,LinearMap.coe_mk,AddHom.coe_mk,eval_add,hb,eval_finsetSum,eval_smul,hu,
      Pi.add_apply,Finset.sum_apply,Pi.smul_apply]
  have iden := identified xs _ distinct p (b + mix u t) dp degree (threshold.trans_le size)
    (fun i hi => eval i (sb i hi) (fun j => su j i hi))
  refine ⟨b,u,db,du,iden,fun i => ⟨fun hi => ⟨sb i hi,fun j => su j i hi⟩,?_⟩⟩
  rintro ⟨hb,hu⟩
  exact mem_filter.mpr ⟨mem_univ _,by rw [iden]; exact eval i hb hu⟩

omit [Fintype F] in
theorem tensor_degree (h : ℕ) (u : Cube h → F[X]) (α : Fin h → F)
    (deg : ∀ j, (u j).natDegree ≤ D) : (tensor h u α).natDegree ≤ D := by
  induction h with
  | zero => exact deg _
  | succ h ih =>
    apply ih
    intro j
    apply (natDegree_add_le _ _).trans
    exact max_le (deg _) ((natDegree_smul_le _ _).trans
      ((natDegree_sub_le _ _).trans (max_le (deg _) (deg _))))

omit [Fintype F] in
theorem tensor_eval (h : ℕ) (u : Cube h → F[X]) (f : Cube h → Fin n → F)
    (α : Fin h → F) (i : Fin n) (x : F) (eq : ∀ j, (u j).eval x = f j i) :
    (tensor h u α).eval x = tensor h f α i := by
  induction h with
  | zero => exact eq _
  | succ h ih =>
    rw [tensor,tensor]
    apply ih
    intro j
    simp only [reduce,delta,base,eval_add,eval_smul,eval_sub,eq,
      Pi.add_apply,Pi.smul_apply,Pi.sub_apply]

theorem tensor_mem (C : I → Submodule F W) (h : ℕ) (f : Cube h → W) (α : Fin h → F)
    (i : I) (hi : tensor h f α ∈ C i) (j : Cube h) (miss : f j ∉ C i) :
    α ∈ tensorBad C h f := mem_filter.mpr ⟨mem_univ _,i,hi,j,miss⟩

theorem tensor_full (xs : Fin n → F) (distinct : Function.Injective xs) (threshold : D < A)
    (h : ℕ) (f : Cube h → Fin n → F) (α : Fin h → F)
    (ok : α ∉ tensorBad (code xs D A) h f)
    (p : F[X]) (dp : p.natDegree ≤ D) (size : A ≤ (matchesAt xs (tensor h f α) p).card) :
    ∃ u : Cube h → F[X], (∀ j, (u j).natDegree ≤ D) ∧ p = tensor h u α ∧
      ∀ i, i ∈ matchesAt xs (tensor h f α) p ↔ ∀ j, (u j).eval (xs i) = f j i := by
  let s : Positions n A := ⟨_,size⟩
  have hit : tensor h f α ∈ code xs D A s :=
    ⟨p,dp,fun _ hi => (mem_filter.mp hi).2⟩
  have each (j : Cube h) : f j ∈ code xs D A s := by
    by_contra miss
    exact ok (tensor_mem _ _ _ _ s hit j miss)
  have ex (j : Cube h) : ∃ q : F[X], q.natDegree ≤ D ∧ ∀ i ∈ s.val, q.eval (xs i) = f j i := each j
  choose u du su using ex
  have iden := identified xs _ distinct p (tensor h u α) dp (tensor_degree h u α du)
    (threshold.trans_le size) (fun i hi => tensor_eval h u f α i _ (fun j => su j i hi))
  refine ⟨u,du,iden,fun i => ⟨fun hi j => su j i hi,?_⟩⟩
  intro all
  exact mem_filter.mpr ⟨mem_univ _,by rw [iden]; exact tensor_eval h u f α i _ all⟩

open WhirClassicalRounds WhirParameters LiftWhirAndGkr

/-- Recheck the strict form needed for the q/(q-1) affine loss. -/
def spare {k : ℕ} {agr : ℚ} (c : Certificate n k agr) :=
  let d := k-1
  let l := threshold d c.A
  (List.range (c.B+1)).all fun i => decide
    (exceptionalNumerator n d c.A c.J c.Z i l <
      (n^2*2^32)*(c.A-d)*(c.A-l+1)*(l-d))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 1600000 in
theorem all_spare :
    (∀ i, spare (main13 i) = true) ∧ (∀ i, spare (main14 i) = true) ∧
    (∀ i, spare (key13 i) = true) ∧ (∀ i, spare (key14 i) = true) ∧
    (∀ i, spare (aux14 i) = true) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals intro i; fin_cases i <;> decide +kernel

variable {k : ℕ} {agr : ℚ}

/-- The remaining scalar geometric estimate at the thresholds checked
by the certificate. No affine or interleaved hypothesis is included. -/
def ScalarEstimate (c : Certificate n k agr) (xs : Fin n → F) :=
  let D := k-1
  let L := threshold D c.A
  ∀ f g : Fin n → F, ∃ d ≤ c.B, ∃ exc : Finset F,
    exc.card * (c.A-D)*(c.A-L+1)*(L-D) ≤ exceptionalNumerator n D c.A c.J c.Z d L ∧
    ∀ z ∉ exc, Full xs D c.A f g z

theorem scalar_line (c : Certificate n k agr) (xs : Fin n → F)
    (strict : spare c = true) (estimate : ScalarEstimate c xs) :
    Line (code xs (k-1) c.A) (n^2*2^32-1) := by
  apply line_of_full
  intro f g
  obtain ⟨d,hd,exc,sz,ok⟩ := estimate f g
  refine ⟨exc,?_,ok⟩
  simp only [spare,List.all_eq_true,List.mem_range,decide_eq_true_eq] at strict
  have h := sz.trans_lt (strict d (by omega))
  have b := Nat.lt_of_mul_lt_mul_right (Nat.lt_of_mul_lt_mul_right (Nat.lt_of_mul_lt_mul_right h))
  omega

theorem adjusted {C : I → Submodule F W} {B : ℕ} (line : Line C (B-1))
    (fits : B ≤ Fintype.card F) (a : W) (rows : R → W) :
    (univ.filter (rowBad C a rows)).card * Fintype.card F ≤ Fintype.card (R → F) * B := by
  have h := rows_bound line a rows
  have q := Fintype.one_lt_card (α := F)
  have m : (B-1)*Fintype.card F ≤ B*(Fintype.card F-1) := by
    rw [Nat.sub_mul,Nat.mul_sub,one_mul,mul_one]
    omega
  apply Nat.le_of_mul_le_mul_right _ (show 0 < Fintype.card F - 1 by omega)
  rw [mul_right_comm, mul_assoc (Fintype.card _)]
  exact (Nat.mul_le_mul_right _ h).trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ m)

open WhirGoldFour (K)
theorem gold_rows_of_line {a β : ℕ} (bits : a + β ≤ 20)
    (c : Certificate (2^(a+β)) k agr) (xs : Fin (2^(a+β)) → K)
    (line : Line (code xs (k-1) c.A) ((2^(a+β) : ℕ)^2*2^32-1))
    (offset : Fin (2^(a+β)) → K) (rows : R → Fin (2^(a+β)) → K) :
    (univ.filter (rowBad (code xs (k-1) c.A) offset rows)).card * goldExt4Size ≤
      Fintype.card (R → K) * 2^(2*(a+β)+32) := by
  have eq : (2^(a+β) : ℕ)^2*2^32 = 2^(2*(a+β)+32) := by
    rw [← pow_mul, ← pow_add,Nat.mul_comm (a+β) 2]
  have fits : (2^(a+β) : ℕ)^2*2^32 ≤ Fintype.card K := by
    rw [eq,WhirGoldFour.card]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (show 2*(a+β)+32 ≤ 72 by omega)).trans
      (by decide +kernel)
  rw [← eq,← WhirGoldFour.card]
  exact adjusted line fits offset rows

theorem gold_rows {a β : ℕ} (bits : a + β ≤ 20)
    (c : Certificate (2^(a+β)) k agr) (xs : Fin (2^(a+β)) → K)
    (strict : spare c = true) (estimate : ScalarEstimate c xs)
    (offset : Fin (2^(a+β)) → K) (rows : R → Fin (2^(a+β)) → K) :
    (univ.filter (rowBad (code xs (k-1) c.A) offset rows)).card * goldExt4Size ≤
      Fintype.card (R → K) * 2^(2*(a+β)+32) :=
  gold_rows_of_line bits c xs (scalar_line c xs strict estimate) offset rows

theorem gold_affine_full_of_line {a β : ℕ} (bits : a + β ≤ 20)
    (c : Certificate (2^(a+β)) k agr) (xs : Fin (2^(a+β)) → K)
    (distinct : Function.Injective xs) (line : Line (code xs (k-1) c.A) ((2^(a+β) : ℕ)^2*2^32-1))
    (offset : Fin (2^(a+β)) → K) (rows : R → Fin (2^(a+β)) → K) :
    ∃ exc : Finset (R → K),
      (exc.card : ℚ) / Fintype.card (R → K) ≤ errBeyondJohnson a β goldExt4Size ∧
      ∀ t ∉ exc, ∀ p : K[X], p.natDegree < k → c.A ≤ (matchesAt xs (offset + mix rows t) p).card →
        ∃ b : K[X], ∃ u : R → K[X], b.natDegree < k ∧ (∀ j, (u j).natDegree < k) ∧
          p = b + mix u t ∧
          ∀ i, i ∈ matchesAt xs (offset + mix rows t) p ↔
            b.eval (xs i) = offset i ∧ ∀ j, (u j).eval (xs i) = rows j i := by
  refine ⟨univ.filter (rowBad (code xs (k-1) c.A) offset rows),?_,?_⟩
  · have z : 0 < goldExt4Size := by decide +kernel
    unfold errBeyondJohnson
    rw [div_le_div_iff₀ (by positivity) (by positivity),mul_comm _ (Fintype.card (R → K) : ℚ)]
    exact_mod_cast gold_rows_of_line bits c xs line offset rows
  intro t ht p dp size
  have ok : ¬rowBad (code xs (k-1) c.A) offset rows t :=
    fun h => ht (mem_filter.mpr ⟨mem_univ _,h⟩)
  have ka := (WhirClassicalRounds.numeric c).1.1
  have hk := c.degree
  obtain ⟨b,u,db,du,e,m⟩ := affine_full xs offset rows distinct (show k-1 < c.A by omega)
    t ok p (by omega) size
  exact ⟨b,u,by omega,fun j => by have := du j; omega,e,m⟩

theorem gold_affine_full {a β : ℕ} (bits : a + β ≤ 20)
    (c : Certificate (2^(a+β)) k agr) (xs : Fin (2^(a+β)) → K)
    (distinct : Function.Injective xs) (strict : spare c = true) (estimate : ScalarEstimate c xs)
    (offset : Fin (2^(a+β)) → K) (rows : R → Fin (2^(a+β)) → K) :
    ∃ exc : Finset (R → K),
      (exc.card : ℚ) / Fintype.card (R → K) ≤ errBeyondJohnson a β goldExt4Size ∧
      ∀ t ∉ exc, ∀ p : K[X], p.natDegree < k → c.A ≤ (matchesAt xs (offset + mix rows t) p).card →
        ∃ b : K[X], ∃ u : R → K[X], b.natDegree < k ∧ (∀ j, (u j).natDegree < k) ∧
          p = b + mix u t ∧
          ∀ i, i ∈ matchesAt xs (offset + mix rows t) p ↔
            b.eval (xs i) = offset i ∧ ∀ j, (u j).eval (xs i) = rows j i :=
  gold_affine_full_of_line bits c xs distinct (scalar_line c xs strict estimate) offset rows

theorem gold_tensor_full_of_line {a β : ℕ}
    (c : Certificate (2^(a+β)) k agr) (xs : Fin (2^(a+β)) → K)
    (distinct : Function.Injective xs) (line : Line (code xs (k-1) c.A) ((2^(a+β) : ℕ)^2*2^32-1))
    (h : ℕ) (f : Cube h → Fin (2^(a+β)) → K) :
    ∃ exc : Finset (Fin h → K),
      (exc.card : ℚ) / Fintype.card (Fin h → K) ≤ h * errBeyondJohnson a β goldExt4Size ∧
      ∀ t ∉ exc, ∀ p : K[X], p.natDegree < k → c.A ≤ (matchesAt xs (tensor h f t) p).card →
        ∃ u : Cube h → K[X], (∀ j, (u j).natDegree < k) ∧ p = tensor h u t ∧
          ∀ i, i ∈ matchesAt xs (tensor h f t) p ↔ ∀ j, (u j).eval (xs i) = f j i := by
  refine ⟨tensorBad (code xs (k-1) c.A) h f,?_,?_⟩
  · have z : 0 < goldExt4Size := by decide +kernel
    have b := tensor_bound line h f
    rw [← pow_mul,← pow_add,Nat.mul_comm (a+β) 2] at b
    unfold errBeyondJohnson
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), Fintype.card_fun,
      Fintype.card_fin,← WhirGoldFour.card]
    exact_mod_cast b.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))
  intro t ht p dp size
  have ka := (WhirClassicalRounds.numeric c).1.1
  have hk := c.degree
  obtain ⟨u,du,e,m⟩ := tensor_full xs distinct (show k-1 < c.A by omega) h f t ht p (by omega) size
  exact ⟨u,fun j => by have := du j; omega,e,m⟩

theorem gold_tensor_full {a β : ℕ}
    (c : Certificate (2^(a+β)) k agr) (xs : Fin (2^(a+β)) → K)
    (distinct : Function.Injective xs) (strict : spare c = true) (estimate : ScalarEstimate c xs)
    (h : ℕ) (f : Cube h → Fin (2^(a+β)) → K) :
    ∃ exc : Finset (Fin h → K),
      (exc.card : ℚ) / Fintype.card (Fin h → K) ≤ h * errBeyondJohnson a β goldExt4Size ∧
      ∀ t ∉ exc, ∀ p : K[X], p.natDegree < k → c.A ≤ (matchesAt xs (tensor h f t) p).card →
        ∃ u : Cube h → K[X], (∀ j, (u j).natDegree < k) ∧ p = tensor h u t ∧
          ∀ i, i ∈ matchesAt xs (tensor h f t) p ↔ ∀ j, (u j).eval (xs i) = f j i :=
  gold_tensor_full_of_line c xs distinct (scalar_line c xs strict estimate) h f

abbrev Graph (F : Type) [Field F] := F[X] × F[X]

def common (xs f g : Fin n → F) (p : Graph F) :=
  matchesAt xs f p.1 ∩ matchesAt xs g p.2

def accidental (xs f g : Fin n → F) (p : Graph F) (i : Fin n) :=
  univ.filter fun z : F =>
    (p.1 + C z * p.2).eval (xs i) = (f + z • g) i

def errors (xs f g : Fin n → F) (p : Graph F) :=
  (univ \ common xs f g p).biUnion (accidental xs f g p)

theorem accidental_one (xs f g : Fin n → F) (p : Graph F) (i : Fin n)
    (outside : i ∉ common xs f g p) : (accidental xs f g p i).card ≤ 1 := by
  refine card_le_one.mpr ?_
  intro a ha b hb
  have x := (mem_filter.mp ha).2
  have y := (mem_filter.mp hb).2
  simp only [eval_add,eval_mul,eval_C,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at x y
  by_contra ne
  have eq : (a-b)*(p.2.eval (xs i) - g i) = 0 := by linear_combination x - y
  have h := sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left (sub_ne_zero.mpr ne))
  rw [h] at x
  exact outside (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,add_right_cancel x⟩,
    mem_filter.mpr ⟨mem_univ _,h⟩⟩)

theorem errors_count (xs f g : Fin n → F) (p : Graph F) {L : ℕ}
    (many : L ≤ (common xs f g p).card) : (errors xs f g p).card ≤ n-L := by
  unfold errors
  refine card_biUnion_le.trans ((sum_le_sum fun i hi =>
    accidental_one xs f g p i (mem_sdiff.mp hi).2).trans ?_)
  rw [sum_const,smul_eq_mul,mul_one,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
  omega

theorem exact_graph (xs f g : Fin n → F) (p : Graph F) (z : F) (good : z ∉ errors xs f g p) :
    matchesAt xs (f + z • g) (p.1 + C z * p.2) = common xs f g p := by
  ext i
  constructor
  · intro hit
    by_contra outside
    exact good (mem_biUnion.mpr ⟨i,mem_sdiff.mpr ⟨mem_univ _,outside⟩,
      mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hit).2⟩⟩)
  · intro hi
    obtain ⟨hf,hg⟩ := mem_inter.mp hi
    apply mem_filter.mpr
    exact ⟨mem_univ _,by rw [eval_add,eval_mul,eval_C,(mem_filter.mp hf).2,(mem_filter.mp hg).2]; rfl⟩

open WhirInterpolation WhirLine
/-- Residual geometric counts in Lemma 4.2 specialized to Lemma C.1.
The ordinary tail and points outside the graphs are budgeted separately.
Only solutions of the normalized differential equation need coverage. -/
def GraphEstimate (c : Certificate n k agr) (xs : Fin n → F) :=
  let D := k-1
  let L := threshold D c.A
  ∀ f g : Fin n → F, ∀ q : VectorP F D c.A c.m c.B c.J,
    (∀ i, Weight i.1.val c.Z (q i)) →
    (∀ z : F, (fun i => (q i).eval z) ≠ 0) →
    ∃ d ≤ c.B, ∃ (pre off : Finset F) (graphs : Finset (Graph F)),
      pre.card * (c.A-D) ≤ ordinaryNumerator n D c.A (c.J-d) c.Z ∧
      off.card * (c.A-D) * (c.A-L+1) ≤ (n-L+1)*(n-D)*(degrees D c.J c.Z d d).2 ∧
      graphs.card * (L-D) ≤ (n-D)*(degrees D c.J c.Z d d).1 ∧
      (∀ r ∈ graphs, r.1.natDegree ≤ D ∧ r.2.natDegree ≤ D ∧ L ≤ (common xs f g r).card) ∧
      ∀ z ∉ pre, z ∉ off → ∀ p : F[X], p.natDegree ≤ D →
        c.A ≤ (matchesAt xs (f + z • g) p).card →
        specialize (fun i => (q i).eval z) 1 p = 0 →
        (∃ u v : F[X], u.natDegree ≤ D ∧ v.natDegree ≤ D ∧ p = u + C z * v ∧
          matchesAt xs (f + z • g) p = matchesAt xs f u ∩ matchesAt xs g v) ∨
        ∃ r ∈ graphs, p = r.1 + C z * r.2

theorem combine_counts {J Z d L b x y r : ℕ}
    (pre : x * (A-D) ≤ ordinaryNumerator n D A (J-d) Z)
    (off : y * (A-D) * (A-L+1) ≤ (n-L+1)*(n-D)*(degrees D J Z d d).2)
    (graphs : r * (L-D) ≤ (n-D)*(degrees D J Z d d).1)
    (total : b ≤ x+y+r*(n-L)) :
    b*(A-D)*(A-L+1)*(L-D) ≤ exceptionalNumerator n D A J Z d L := by
  unfold exceptionalNumerator
  calc
    _ ≤ (x+y+r*(n-L))*(A-D)*(A-L+1)*(L-D) := by gcongr
    _ = x*(A-D)*(A-L+1)*(L-D) + y*(A-D)*(A-L+1)*(L-D) +
        (n-L)*(r*(L-D))*(A-D)*(A-L+1) := by ring
    _ ≤ _ := by
      dsimp only
      rw [mul_assoc (n-L) (n-D) (degrees D J Z d d).1]
      gcongr

theorem scalar_of_graphs (c : Certificate n k agr) (xs : Fin n → F)
    (distinct : Function.Injective xs) (geom : GraphEstimate c xs) : ScalarEstimate c xs := by
  intro f g
  let y : Fin n → F[X] := fun i => C (f i) + X * C (g i)
  have deg (i : Fin n) : (y i).natDegree ≤ 1 := by unfold y; compute_degree!
  obtain ⟨q,hq,vanish⟩ := line_interpolant c.valid c.degree c.positive xs y distinct deg
  obtain ⟨d,hd,pre,off,graphs,bp,bo,bg,info,cover⟩ :=
    geom f g q hq (fun z => (vanish z).1)
  refine ⟨d,hd,pre ∪ off ∪ graphs.biUnion (errors xs f g),?_,?_⟩
  · refine combine_counts bp bo bg ((card_union_le _ _).trans
      (Nat.add_le_add (card_union_le _ _) (card_biUnion_le.trans ?_)))
    rw [← smul_eq_mul,← sum_const]
    exact sum_le_sum fun r hr => errors_count xs f g r (info r hr).2.2
  intro z good p dp size
  simp only [mem_union,mem_biUnion,not_or] at good
  have h : p.natDegree < k := by have := c.degree; omega
  have solution := (vanish z).2 p h (matchesAt xs (f + z • g) p) size (by
    intro i hi
    rw [(mem_filter.mp hi).2]
    simp only [y,eval_add,eval_mul,eval_X,eval_C,Pi.add_apply,Pi.smul_apply,smul_eq_mul])
  rcases cover z good.1.1 good.1.2 p dp size solution with ordinary | ⟨r,hr,eq⟩
  · exact ordinary
  refine ⟨r.1,r.2,(info r hr).1,(info r hr).2.1,eq,?_⟩
  rw [eq]
  exact exact_graph xs f g r z (fun hit => good.2 ⟨r,hr,hit⟩)
end
end FormalProof4FHE.HasteBoots.WhirAgreement
